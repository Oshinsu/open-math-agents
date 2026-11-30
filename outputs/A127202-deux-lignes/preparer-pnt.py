"""Rebuild PublishedPNT for Lean 4.33.1 from pinned public sources.

Run: python preparer-pnt.py [--target PATH] [--sources-only]
Requires Git and Python 3.9+. Compilation also needs the workspace's Lean 4.33.1
and mathlib v4.33.1 with its build cache. The default target is work/quet-analytic
as used by verifier-lean.ps1. Choose a fresh --target to repeat an existing build.

PrimeNumberTheoremAnd, LeanArchitect, checkdecls, and erdos768-lean carry the
Apache-2.0 license. Their upstream licenses and source notices are preserved in
sources/. port-pnt.patch records the local changes adapting RequestProject/PNT.lean
to this toolchain and adding three axiom audits. Digests below are SHA-256 of UTF-8
source bytes with LF line endings.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1] / "work"
PNT_REPO = "AlexKontorovich/PrimeNumberTheoremAnd"
PNT_REV = "55270df807213fc3584523d09e0311d7dc073ff5"
ERDOS_REPO = "ericlisg/erdos768-lean"
ERDOS_REV = "e46ab245f1e5eb2d1f0b184874c4e32e02ad16c9"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ORIGINAL_SHA = "0420fd11de5c93a2e0857516f4dd9fd6119582b52e34984ab4fe3ed2b7808f6c"
PORTED_SHA = "1b0557ab5a4f250c686682e6cdf49090d555327e0e216f83a9a374f9614fe4cd"
ENTRY = "PrimeNumberTheoremAnd.MediumPNT"
AUDITS = ("MediumPNT", "Erdos768.pnt_li_error", "Erdos768.primes_in_log_interval_proof")


def run(*args, **kwargs):
    return subprocess.check_output(args, text=True, encoding="utf-8", **kwargs).strip()


def verify_source(data, expected):
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"Source digest mismatch: expected {expected}, got {actual}")
    return data


def download_package(repo, rev, dest):
    print(f"Fetching {repo} @ {rev}", flush=True)
    with urlopen(f"https://codeload.github.com/{repo}/tar.gz/{rev}", timeout=180) as stream:
        with tarfile.open(fileobj=stream, mode="r|gz") as archive:
            for member in archive:
                parts = member.name.split("/")[1:]
                if not member.isfile() or not parts:
                    continue
                if any(part in {"", ".", ".."} or "\\" in part or ":" in part for part in parts):
                    raise ValueError(f"Invalid archive path: {member.name}")
                path = Path(*parts)
                if path.suffix != ".lean" and path.name not in {"lake-manifest.json", "LICENSE", "NOTICE"}:
                    continue
                target = dest / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("wb") as handle:
                    shutil.copyfileobj(archive.extractfile(member), handle)
    if not (dest / "LICENSE").is_file():
        raise ValueError(f"Missing upstream LICENSE in {repo}")


def fetch_sources(stage):
    sources = stage / "sources"
    pnt = sources / "PrimeNumberTheoremAnd"
    download_package(PNT_REPO, PNT_REV, pnt)
    manifest = json.loads((pnt / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = {entry["name"]: entry for entry in manifest["packages"]}
    if packages["mathlib"]["rev"] != MATHLIB_REV:
        raise ValueError("Unexpected mathlib revision in the pinned PNT manifest")
    roots = [pnt]
    for name in ("LeanArchitect", "checkdecls"):
        entry = packages[name]
        url = entry["url"]
        if not url.startswith("https://github.com/") or not re.fullmatch(r"[a-f0-9]{40}", entry["rev"]):
            raise ValueError(f"Unexpected GitHub source in manifest for {name}")
        dest = sources / name
        download_package(url.removeprefix("https://github.com/").removesuffix(".git"), entry["rev"], dest)
        roots.append(dest)

    erdos = sources / "erdos768-lean"
    erdos.mkdir()
    raw = f"https://raw.githubusercontent.com/{ERDOS_REPO}/{ERDOS_REV}"
    with urlopen(f"{raw}/LICENSE", timeout=45) as response:
        (erdos / "LICENSE").write_bytes(response.read())
    with urlopen(f"{raw}/RequestProject/PNT.lean", timeout=45) as response:
        original = verify_source(response.read().replace(b"\r\n", b"\n"), ORIGINAL_SHA)
    (erdos / "PNT.lean").write_bytes(original)
    with tempfile.TemporaryDirectory(dir=stage) as patchdir:
        patched = Path(patchdir) / "PublishedPNT.lean"
        patched.write_bytes(original)
        run("git", "init", "--quiet", cwd=patchdir)
        run("git", "-c", "core.autocrlf=false", "apply", "--whitespace=nowarn",
            str(HERE / "port-pnt.patch"), cwd=patchdir)
        port = patched.read_bytes().replace(b"\r\n", b"\n")
        (stage / patched.name).write_bytes(verify_source(port, PORTED_SHA))
    return roots


def dependency_graph(roots):
    files, imports = {}, {}
    pattern = re.compile(r"^(?:(?:public|private|meta|all) )*import +([\w.]+)", re.M)

    def visit(name):
        if name in files:
            return True
        relative = Path(*name.split(".")).with_suffix(".lean")
        for root in roots:
            source = root / relative
            if source.is_file():
                files[name] = root, relative
                text = source.read_text(encoding="utf-8-sig")
                imports[name] = {dep for dep in pattern.findall(text) if visit(dep)}
                return True
        return False

    visit(ENTRY)
    if len(files) != 23:
        raise ValueError(f"Expected 23 prerequisite modules, found {len(files)}")
    return files, imports


def compile_sources(stage, files, imports, lean, mathlib):
    if "version 4.33.1," not in run(str(lean), "--version"):
        raise ValueError("Lean 4.33.1 is required")
    if run("git", "-C", str(mathlib), "rev-parse", "HEAD") != MATHLIB_REV:
        raise ValueError(f"mathlib must be checked out at {MATHLIB_REV}")
    lib = stage / "lib"
    deps = [lib, mathlib / ".lake/build/lib/lean"]
    deps.extend(p / ".lake/build/lib/lean" for p in (mathlib / ".lake/packages").iterdir())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, deps)), LEAN_NUM_THREADS="2",
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])

    def build(name):
        root, relative = files[name]
        output = (lib / relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-o", output, relative], cwd=root, env=env, check=True)
        print(name, flush=True)

    sorter = TopologicalSorter(imports)
    sorter.prepare()
    with ThreadPoolExecutor(max_workers=2) as pool:
        while sorter.is_active():
            ready = sorted(sorter.get_ready())
            list(pool.map(build, ready))
            sorter.done(*ready)
    audit = run(str(lean), "-o", str(lib / "PublishedPNT.olean"), "PublishedPNT.lean",
                cwd=stage, env=env)
    (stage / "port4.txt").write_text(audit + "\n", encoding="utf-8")
    for theorem in AUDITS:
        line = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if line not in audit.splitlines():
            raise ValueError(f"Unexpected axiom report for {theorem}: {audit}")
    print(audit, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=Path, default=WORK / "quet-analytic")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--lean", type=Path, default=WORK / "lean-4.33.1-windows/bin/lean.exe")
    parser.add_argument("--mathlib", type=Path, default=WORK / "mathlib-lts")
    args = parser.parse_args()
    target = args.target.resolve()
    if target.exists():
        parser.error(f"Destination already exists: {target}. Choose a fresh --target.")
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
        stage = Path(temporary) / "build"
        stage.mkdir()
        files, imports = dependency_graph(fetch_sources(stage))
        print(f"Verified {len(files)} modules and port SHA-256 {PORTED_SHA}", flush=True)
        if not args.sources_only:
            compile_sources(stage, files, imports, args.lean.resolve(), args.mathlib.resolve())
        stage.rename(target)
    print(f"Verified output: {target}")


if __name__ == "__main__":
    main()
