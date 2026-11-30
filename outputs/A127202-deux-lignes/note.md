# A127202 et les deux lignes de Sloane

Note préliminaire du 30 novembre 2026. Elle ramène les deux formules à une borne sur le plus petit absent. La [suite du manuscrit](borne-retard.md) propose une preuve de cette borne. L'ensemble reste à relire indépendamment. Le fichier Lean antérieur portait sur la positivité et l'injectivité.

## Question et échelle d'erreur

Soit \(a_n\) la permutation de Quet. Sloane compare son graphique à celui d'A283312 « à de petits écarts locaux près », sans préciser de borne. Nous étudions l'interprétation uniforme au second ordre. Posons \(F(n)=n-n/(2\log n)\), avec le logarithme naturel. Les valeurs qui sont des doubles de premiers devraient vérifier \(a_n=2F(n)+o(n/\log n)\), et toutes les autres \(a_n=F(n)+o(n/\log n)\). À cette précision le coefficient \(1/2\) a un sens. L'existence de la permutation, démontrée par Sloane, est utilisée ci-dessous.

[Suite de Quet](https://oeis.org/A127202) · [Preuve de Sloane](https://oeis.org/A127202/a127202_1.txt) · [Modèle de comparaison](https://oeis.org/A283312) · [Rangs exacts dans le modèle](https://oeis.org/A338362)

## 1. Le premier multiple d'un premier \(p\) à apparaître est \(p\)

Fixons un premier \(p\ge11\) et examinons la partie de la suite avant son premier multiple. Appelons *PGCD entrant* au terme \(y\) le PGCD de \(y\) et du terme juste avant lui. Si le PGCD entrant vaut plus de 1, le nombre \(p\) est disponible et premier avec \(y\). Le prochain terme est donc au plus \(p\).

Tout choix \(z>p\) dans ce préfixe a ainsi un prédécesseur \(y\) de PGCD entrant 1, et \(y<p\). En effet, pour choisir \(y\) avec un nouveau PGCD égal à 1, le PGCD juste avant devait être supérieur à 1, donc \(y\le p\). Le cas initial \(y=2\) vérifie aussi la borne. Tous les multiples inutilisés de chaque diviseur premier \(q\) de \(y\) étaient admissibles pour le choix de \(z\). En particulier, tous les multiples de \(q\) jusqu'à \(p\) ont déjà servi. Un futur prédécesseur inférieur à \(p\) déclenchant un nouveau choix supérieur à \(p\) ne pourra plus être divisible par \(q\). Les prédécesseurs de ces choix ont donc des ensembles de facteurs premiers disjoints. Il y a au plus \(\pi(p-1)\) de ces choix, où \(\pi(x)\) compte les premiers jusqu'à \(x\).

Supposons que le premier multiple de \(p\) soit \(kp\), avec \(k\ge2\). Pour être choisi avant \(p\), il doit suivre un \(y<p\) de PGCD entrant 1 et partager avec \(y\) un diviseur premier \(q\). Alors \(q\mid k\). Tous les multiples de \(q\) strictement compris entre \(p\) et \(qp\) étaient des candidats plus petits que \(kp\). Il a donc fallu en consommer au moins

\[
p-1-\lfloor p/q\rfloor\ \ge\ (p-1)/2.
\]

Ce sont des choix antérieurs supérieurs à \(p\). Or \(\pi(p-1)<(p-1)/2\) pour \(p\ge11\) car 1 et 9 sont deux impairs non premiers et 2 est le seul premier pair. Contradiction. Pour \(p=2,3,5,7\), le début \(1,2,4,3,6,5,10,7,14\) suffit.

Il s'ensuit que \(p\) arrive avec un PGCD entrant égal à 1. Son successeur doit être un multiple de \(p\) et le plus petit encore libre est \(2p\). En outre les premiers apparaissent dans leur ordre naturel. Si un premier \(r<p\) manquait encore au moment du choix de \(p\), aucun multiple de \(r\) ne serait apparu. Tout comme \(p\), le candidat \(r\) donnerait donc le PGCD 1 et aurait priorité. Le début de la suite règle le cas initial.

## 2. Une identité exacte pour le rang d'un premier

Soit \(R(p)\) le rang de \(p\). Juste après son apparition, notons \(H_p\) le nombre de valeurs manquantes inférieures à \(p\), et \(E_p\) le nombre de termes déjà apparus qui dépassent \(p\) et qui ne sont pas le double d'un premier. Les doubles déjà apparus au-dessus de \(p\) sont exactement les \(2q\) avec \(p/2<q<p\) premier. En comptant toutes les valeurs présentes, on obtient

\[
R(p)=p+\pi(p)-1-\pi(p/2)+E_p-H_p.
\]

De plus \(0\le E_p\le\pi(\sqrt p)\). En effet, avant \(p\), un choix supérieur à \(p\) qui ne soit pas un double de premier suit forcément un composé \(y<p\), par la partie 1. Son plus petit facteur premier est au plus \(\sqrt p\). Les facteurs ainsi affectés sont distincts, par le même argument de saturation des multiples. En particulier l'écart positif au rang prévu dans A283312 est \(o(p/\log p)\). Obtenir le contrôle dans l'autre sens nécessite une borne sur les entiers manquants.

## 3. Les grandes excursions des termes ordinaires

Appelons ordinaire tout terme qui n'est pas le double d'un premier. Uniformément sur tous les termes ordinaires \(z\) antérieurs à \(p\), on a \(z\le p+o(p/\log p)\) lorsque \(p\) parcourt les premiers. Voici un argument de crible pour préciser l'échelle.

Fixons \(\varepsilon>0\), posons \(T=\sqrt p\), \(L=\varepsilon p/\log p\), et supposons qu'un tel \(z>p+L\) survienne. Son prédécesseur \(y<p\) est composé. Prenons son plus petit facteur premier \(q\le T\). Le PGCD entrant en \(y\) vaut 1. Tout nombre \(w=4qk\) dans \(]p,p+L]\) aurait donc convenu. Tous ces \(w\) ont déjà servi et sont ordinaires (pour \(p>4\)). Les \(k\) parcourent un intervalle de longueur \(L/(4q)\), à une unité d'arrondi près.

Pour \(q\le\delta T\), il y a au moins \(\varepsilon T/(4\delta\log p)-1\) de ces entiers. Fixons \(\delta=\min(1/2,\varepsilon/32)\). Pour \(p\) grand, cela dépasse \(\pi(T)\), par le théorème des nombres premiers, en contradiction avec la partie 2.

Pour \(q>\delta T\), posons \(\eta=\min(1/4,\varepsilon/64)\). Les \(k\) sont au plus \(T/(2\delta)\) pour \(p\) grand. Ceux possédant un facteur premier \(s>\eta T\) s'écrivent \(k=bs\), avec \(b\le1/(2\delta\eta)\). Pour chacun de ces entiers \(b\), la proportion des \(k\) de cette forme dans l'intervalle tend vers zéro. En effet les premiers ont densité tendant uniformément vers zéro dans tout intervalle de longueur tendant vers l'infini. Pour le voir, cribler par les premiers jusqu'à une borne fixe \(B\). Dans chaque période de longueur \(\prod_{r\le B,\ r\ \mathrm{premier}}r\), la fraction survivante est \(\prod_{r\le B}(1-1/r)\), produit sur les premiers. On fait croître d'abord la longueur, puis \(B\). L'argument s'applique à l'intervalle des \(s=k/b\), dont la longueur tend vers l'infini uniformément ici.

Il reste donc au moins \((1-o(1))\varepsilon T/(4\log p)\) valeurs de \(k\) dont tous les facteurs premiers sont au plus \(\eta T\). Quand \(w=4qk>p\) a été choisi, son prédécesseur devait partager avec lui un facteur premier. Ce facteur ne peut être \(q\), car \(y<p\), multiple de \(q\), était encore libre et aurait été préféré à \(w\). C'est donc 2 ou un facteur de \(k\), au plus \(\eta T\). Pour des \(w\) distincts ces facteurs sont distincts par la partie 1. Or \(\pi(\eta T)\sim2\eta T/\log p\), ce qui est insuffisant. Cette contradiction pour tout \(\varepsilon\) établit la borne annoncée.

## 4. Une estimation équivalente à cette version des deux lignes

Définissons \(m(p)\) comme le plus petit entier positif inutilisé **juste avant** de choisir \(p\). Notre condition suffisante est

\[
p-m(p)=o(p/\log p).
\]

En effet \(0\le H_p\le p-m(p)\). Par la partie 2 et le théorème des nombres premiers, \(R(p)=p+p/(2\log p)+o(p/\log p)\). Si \(p<P\) sont deux premiers consécutifs, \(P-p=o(p/\log p)\), par exemple par le théorème de Baker, Harman et Pintz. Entre les deux rangs \(R(p)\le n<R(P)\), l'encadrement par ces rangs donne \(n=p+p/(2\log p)+o(p/\log p)\). Tout terme ordinaire de cet intervalle est au moins \(m(p)\) et au plus \(P+o(P/\log P)\) par la partie 3. Ainsi \(a_n=p+o(p/\log p)=F(n)+o(n/\log n)\). L'unique double de premier dans cet intervalle est \(2p\), au rang \(R(p)+1\), ce qui donne l'autre formule.

Réciproquement, supposons les deux formules uniformes. Le nombre \(h=m(p)\le p\) est ordinaire pour \(p>2\). Tout double de premier \(2q\le p\) est déjà apparu juste après \(q<p\), avant \(p\). Si \(n\) est le rang de \(h\) et \(r=R(p)\), alors \(n\ge r\). La formule de la branche ordinaire donne \(p=F(r)+o(r/\log r)\) et \(h=F(n)+o(n/\log n)\). Comme \(h\le p\), \(r\sim p\) et \(F(n)\sim n\), les deux indices sont de l'ordre de \(p\). La croissance de \(F\) donne \(h\ge F(r)-o(p/\log p)=p-o(p/\log p)\). Cela établit la nécessité de la même estimation.

J'ai essayé de borner \(p-m(p)\) par le temps d'attente du plus petit absent. Si un entier \(h\) reste disponible pendant plusieurs choix successifs strictement supérieurs à \(h\), il est rejeté à chacun d'eux. Pour deux rejets consécutifs, les PGCD entrants \(g,g'\) vérifient \(g'\mid g\) strictement. En effet \(g=\gcd(y,h)\), puis \(g'=\gcd(y,z)=\gcd(z,h)\) pour le choix \(z\) qui suit \(y\). Donc \(g'\) divise \(y\) et \(h\), et la règle impose \(g'\ne g\). Une série de tels choix a longueur au plus \(1+\lfloor\log_2 h\rfloor\). Le problème restant est qu'un choix inférieur à \(h\) interrompt la série et peut recommencer le décompte. Cette borne locale n'a pas donné le contrôle global requis sur \(m(p)\).

[Théorème sur les écarts entre premiers](https://doi.org/10.1112/plms/83.3.532)

## 5. Vérification numérique indépendante

Le script joint calcule directement la suite de Quet. Il ne présuppose ni l'ordre des premiers ni la règle du double. Il compare chaque terme de la partie commune à la table officielle. La mesure du décalage de rang compare la position d'une **même valeur** dans les deux permutations.

Sur 3 000 000 de termes, les 75 000 termes de référence concordent. L'écart maximal de rang est de 52 pour les doubles de premiers et de 2 391 pour les autres valeurs. Le maximum observé de \(p-m(p)\) est 9, pour \(p=2\,279\,413\), au rang 2 358 980. Le maximum de \(H_p\) est 4. Ces maxima ne donnent aucune borne uniforme sur la suite infinie.

Depuis la racine du projet, la commande de reproduction est

~~~sh
python outputs/A127202-deux-lignes/experience.py work/b127202-reference.txt --terms 3000000
~~~

[Table de référence à télécharger](https://oeis.org/A127202/b127202.txt) · [Code](experience.py) · [Mesures](mesures.json)
