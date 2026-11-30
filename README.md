# A127202: certificate against the proposed Left to Solve target

This revision uses the proposed asymptotic target as OMA.S_oeis_a127202.main. The final declaration OMA.solution has exactly its type. The supporting positivity proof now states its own type explicitly. See the [second fresh build log](outputs/A127202-deux-lignes/validation-cible-proposee.txt). The [original archived revision](https://github.com/Oshinsu/open-math-agents/tree/b0ec9bcf6bcb3f027088cb82304124b23a16f536) checks against the registration as it existed before the proposal.

This branch contains the full AI-assisted Lean proof submitted by BYSS Group for review. The sequence is Leroy Quet's greedy permutation. On March 12, 2017 N. J. A. Sloane conjectured that its graph follows the two curves of A283312. We formalize the approximation as a uniform little-o error across all positive indices. Let F(n) = n − n/(2 log n). The reference value is 2F(n) when a(n) is twice a prime and F(n) otherwise. The difference between a(n) and its reference value, divided by n/log n, tends to zero.

* [Statement in terms of the registered sequence and proof](outputs/A127202-deux-lignes/CertificatDeuxLignes.lean)
* [Full source tree](outputs/A127202-deux-lignes/), [reproduction instructions](outputs/A127202-deux-lignes/REPRODUIRE.md) and [fresh build log](outputs/A127202-deux-lignes/validation-lean.txt)
* [First part of the argument](outputs/A127202-deux-lignes/note.md), [least missing integer estimate](outputs/A127202-deux-lignes/borne-retard.md), and [adversarial read-through by another agent](outputs/A127202-deux-lignes/relecture-independante.md)
* [Original conjecture](https://oeis.org/A127202) and [the model, equations (4) and (5)](https://oeis.org/A283312)

Lean 4.33.1 reports only propext, Classical.choice and Quot.sound for Quet.asymptotique_explicite. The proposed registry declaration contains the standard target placeholder. The OMA.solution audit excludes any dependency on that placeholder. The current Left to Solve target concerns positivity and injectivity. Its review and CI status are distinct from review of the asymptotic theorem.

The PNT dependency has its own pinned sources, attribution and reproduction script. The source file manifest lists SHA-256 checksums. The authors of the OEIS entries, Sloane's permutation proof and the dependencies retain credit for those contributions.
