# Vérifier les deux lignes d’A127202

L’énoncé mathématique directement lisible figure dans `CertificatDeuxLignes.lean`, sous le nom `Quet.asymptotique_explicite`. Il porte sur `OMA.S_oeis_a127202.a`. Le théorème `critere_branche_haute` y identifie les termes qui valent deux fois un nombre premier. Dans `RetardGlobal.lean`, le maximum du retard du premier entier manquant jusqu’à X est en O(X/log² X). L’hypothèse `PrimeWindows` de ce lemme est démontrée par `prime_windows_concrete` dans `FenetresQuet.lean`.

## Refaire la vérification sous Windows

L’archive des sources reproduit l’arborescence utilisée par les scripts. Depuis le répertoire où vous l’avez extraite, placez la distribution officielle de Lean 4.33.1 dans `work/lean-4.33.1-windows`, avec `bin/lean.exe` et `bin/lake.exe`. Git, Python et PowerShell sont nécessaires. La commande `lake exe cache get` télécharge le cache de Mathlib. [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) · [Révision de Mathlib](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)

```powershell
$env:PATH = (Resolve-Path work/lean-4.33.1-windows/bin).Path + ';' + $env:PATH
git clone https://github.com/leanprover-community/mathlib4.git work/mathlib-lts
git -C work/mathlib-lts checkout 0df444a360eaa60ab8c11dca51a86af692955474
Push-Location work/mathlib-lts
lake exe cache get
Pop-Location
python outputs/A127202-deux-lignes/preparer-pnt.py
& ./outputs/A127202-deux-lignes/verifier-lean.ps1 -Fresh
```

Le premier script récupère les sources épinglées du théorème des nombres premiers, vérifie les empreintes, applique le port fourni et compile ses dépendances. Le second crée un cache neuf et reconstruit la suite officielle puis toute la preuve. L’énoncé d’origine de Left to Solve comporte un `sorry` dans son propre lemme de positivité et d’injectivité. Le fichier `outputs/oeis-a127202.lean` en fournit une preuve séparée. Le vérificateur rejette toute dépendance du certificat final à `sorryAx` ou à un autre axiome en dehors des trois axiomes usuels listés ci-dessous.

```text
'Quet.deux_lignes_A127202' depends on axioms: [propext, Classical.choice, Quot.sound]
'Quet.asymptotique_explicite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Quet.critere_branche_haute' depends on axioms: [propext, Quot.sound]
```

Les deux notes de recherche et leur contrelecture sont conservées dans leur version examinée. Le certificat remplace l’argument de crible de la première note par la construction de `CribleQuet.lean` et `CroissanceQuet.lean`. La comparaison historique avec les courbes publiées par Sloane repose sur les équations (4) et (5) de la fiche A283312. [Suite de Quet](https://oeis.org/A127202) · [Modèle de Sloane](https://oeis.org/A283312)
