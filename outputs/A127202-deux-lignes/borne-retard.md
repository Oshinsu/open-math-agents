# A127202 — le retard du plus petit entier manquant

Manuscrit de travail du 30 novembre 2026. Démonstration candidate sur papier, à soumettre à une relecture indépendante. Les vérifications numériques portent sur des préfixes finis. La preuve Lean antérieure portait sur un autre énoncé.

## Résultat proposé

Pour un premier \(p\), notons \(R(p)\) son rang dans A127202 et \(m(p)\) le plus petit entier positif encore absent juste avant ce rang. Nous obtenons

\[
\max_{p\le X,\ p\ {\rm premier}} (p-m(p))=O(X/\log^2 X).
\tag{1}
\]

En particulier \(p-m(p)=o(p/\log p)\) pour les premiers tendant vers l'infini. La [note préliminaire, parties 1 à 4](note.md) donne alors les deux formules, avec \(F(n)=n-n/(2\log n)\) et le logarithme naturel,

\[
a_n=\begin{cases}
2F(n)+o(n/\log n) &\text{si }a_n\text{ est le double d'un premier},\\
F(n)+o(n/\log n) &\text{sinon}.
\end{cases}
\tag{2}
\]

L'échelle d'erreur dans (2) précise la formulation qualitative de Sloane. Elle est assez fine pour déterminer le coefficient du terme en \(n/\log n\). Les identités exactes, terme à terme, de la permutation modèle A283312 sont propres à cette permutation. [Question de Sloane](https://oeis.org/A127202) · [Modèle A283312](https://oeis.org/A283312)

## Notation et préliminaires

La suite choisit le plus petit entier positif inutilisé qui change le PGCD des deux derniers termes. Le PGCD entrant en \(y=a_j\) est \(\gcd(a_{j-1},y)\). Sloane a prouvé que la suite est une permutation. Nos préliminaires établissent que les premiers paraissent dans l'ordre, que le premier multiple de \(p\) rencontré est \(p\), et que son successeur est \(2p\). Au rang \(R(r)\), les termes déjà vus supérieurs au premier \(r\) sont les \(2s\) avec \(r/2<s<r\) premier, ainsi que \(E_r\le\pi(\sqrt r)\) autres termes. En effet, tout saut ordinaire au-dessus de \(r\) avant son apparition part d'un composé \(y<r\) de PGCD entrant 1. Tous les multiples de chaque facteur premier de \(y\) jusqu'à \(r\) sont déjà épuisés. Les prédécesseurs de deux tels sauts ont donc des facteurs premiers disjoints, et chacun a un facteur premier au plus \(\sqrt r\). [Preuve de permutation de Sloane](https://oeis.org/A127202/a127202_1.txt) · [Détails des préliminaires](note.md)

Soit \(H_r\) le nombre d'entiers \(<r\) absents au rang \(R(r)\). Dès qu'un premier \(r>2\) est choisi, son prédécesseur \(y\) est premier avec \(r\), donc son PGCD entrant \(g\) est supérieur à 1. Pour chaque absent \(s<r\), la priorité au plus petit candidat donne \(\gcd(y,s)=g\). Tous ces absents sont multiples de \(g\).

On utilisera à plusieurs reprises la règle suivante. Si les éléments d'un ensemble non vide \(S\) restent disponibles et qu'un choix \(z>\max S\) suit \(y\), alors le PGCD entrant en \(y\) vaut \(\gcd(y,s)\) pour chaque \(s\in S\), donc \(\gcd(y,\gcd S)\). En revanche \(\gcd(y,z)\) diffère de ce PGCD entrant.

## 1. Un groupe d'absents qui subsiste entre deux premiers

Prenons deux premiers impairs \(Q<P\). Soit \(S\) l'ensemble des entiers \(\le Q\) encore absents au rang \(R(P)\). Supposons que \(\gcd S=\ell^a\), où \(\ell\) est premier et \(a\ge1\). Tous les absents inférieurs à \(Q\) au rang \(R(Q)\) sont multiples de \(\ell\). En effet, le PGCD \(g>1\) au moment du choix de \(Q\) divise \(\gcd S\), et tous ces absents sont multiples de \(g\). Le même raisonnement au choix de \(P\) montre que tous les absents inférieurs à \(P\) au rang \(R(P)\) sont multiples de \(\ell\).

Dans le bloc de termes de rang \(R(Q)+1,\ldots,R(P)\), écrivons M pour multiple de \(\ell\), N pour non-multiple. Chaque N est supérieur à \(Q\), puisque tous les non-multiples jusqu'à \(Q\) étaient déjà parus. Par conséquent, à chaque choix d'un N, tout \(S\) a été écarté.

* Trois N successifs sont impossibles. Lors du passage du premier N au deuxième N, le PGCD entrant vaut 1 par la règle sur \(S\). Le nouveau PGCD est donc supérieur à 1. Un troisième N exigerait à nouveau un PGCD entrant égal à 1.
* Deux séries de N sont séparées par au moins deux M. Lorsqu'un M est suivi d'un N, le PGCD entrant en ce M est divisible par \(\ell\), donc le terme précédent est lui aussi un M.
* Pour \(\ell=2\), chaque premier du bloc forme à lui seul une série de N. Il ne peut suivre un N, car ce pas exigerait un changement depuis le PGCD 1, alors que le premier est premier avec son prédécesseur. Son successeur est son double.

Posons \(B_\ell(r)=\#\mathrm M-\#\mathrm N\) dans la suite jusqu'à \(R(r)\) inclus. Affectons à chaque série de N, sauf éventuellement la première, deux M immédiatement antérieurs. Ils sont distincts d'une série à l'autre. Ainsi

\[
B_\ell(P)-B_\ell(Q)\ge -2+
\begin{cases}\pi(P)-\pi(Q)&\ell=2,\\0&\ell>2.\end{cases}
\tag{3}
\]

Pour la première série, l'écart de deux M couvre aussi le cas d'un premier isolé au bord du bloc.

## 2. Le nombre de trous à un premier record

Fixons \(X\) grand, \(L=X/\log^2 X\), et posons
\[
D=\max_{p\le X}(p-m(p)),\qquad K=\max_{p\le X}H_p,
\]
les maxima portant sur les premiers. Nous allons montrer \(K\le D/6+O(L)\).

Choisissons \(P\le X\) tel que \(H_P=K\). Si \(P\le 3L\), l'assertion est immédiate. Sinon prenons un premier \(Q\) dans \([P-L,P-L/2]\). Uniformément dans cette plage, on a
\[
\pi(P/2)-\pi(Q/2)\gg L/\log X,\qquad
\pi(P/2)-\pi(Q/2)=O(L/\log X).
\tag{4}
\]
Ces estimations et l'existence de \(Q\) découlent du théorème quantitatif des nombres premiers. Sur \([L/2,X]\), le logarithme est équivalent à \(\log X\), et l'erreur classique \(\pi(t)-\mathrm{li}(t)=O(t/\log^5 t)\) est \(o(L/\log X)\) uniformément. [Borne publiée pour l'erreur du théorème des nombres premiers](https://doi.org/10.1016/j.jmaa.2023.127460)

Considérons \(S\) comme en partie 1. S'il est vide, \(K\le P-Q\). Sinon son PGCD est supérieur à 1, car le choix de \(P\) exige un diviseur commun à tous les absents inférieurs. Si ce PGCD contient deux facteurs premiers distincts, chaque élément de \(S\) est multiple d'un même entier au moins égal à 6. Tous sont dans \([m(P),Q]\), de longueur au plus \(D\). D'où
\[
K\le D/6+1+(P-Q).
\]

Il reste à exclure le cas \(\gcd S=\ell^a\). Pour \(r=Q,P\), le comptage signé à ce rang donne exactement
\[
B_\ell(r)=2\lfloor r/\ell\rfloor-r-H_r+b_\ell(r)+e_\ell(r).
\tag{5}
\]
Ici \(b_\ell(r)\) est la contribution signée des doubles de premiers déjà présents au-dessus de \(r\), et \(|e_\ell(r)|\le\pi(\sqrt r)\). Le signe de \(-H_r\) provient du fait que tous les trous rencontrés sont des M. Écrivons \(T_r=\pi(r)-1-\pi(r/2)\), le nombre de doubles en question.

Pour \(\ell=2\), \(b_2(r)=T_r\) et \(2\lfloor r/2\rfloor-r=-1\). Les équations (3) et (5) donnent
\[
H_P-H_Q\le 2+2\pi(\sqrt X)-\big(\pi(P/2)-\pi(Q/2)\big)<0
\]
pour \(X\) assez grand, par (4).

Pour \(\ell>2\), au plus un de ces doubles est divisible par \(\ell\), à savoir \(2\ell\). Ainsi \(b_\ell(r)=-T_r+O(1)\), avec constante absolue. En soustrayant (5) aux deux extrémités et en appliquant (3), on trouve
\[
H_P-H_Q\le -(1-2/\ell)(P-Q)
 +\pi(P/2)-\pi(Q/2)+2\pi(\sqrt X)+O(1)<0.
\]
On a ici supprimé le terme négatif \(-(\pi(P)-\pi(Q))\). La contradiction avec la maximalité de \(H_P\) exclut les deux cas, et établit
\[
K\le D/6+O(L). \tag{6}
\]

## 3. Les passages qui recommencent après un entier plus petit

Choisissons maintenant \(p\le X\) tel que \(p-m(p)=D\), et posons \(h=m(p)\). Pour établir \(D=O(L)\), raisonnons par l'absurde le long d'une suite de \(X\) telle que \(D/L\to\infty\). Alors (6) donne \(K\le D/6+o(D)\). Soit \(q\) le premier premier strictement supérieur à \(h\). On a \(q-h=O(L)\) uniformément. Pour \(h\ge 2L\), cela suit du même théorème quantitatif sur \([h,h+L]\). Pour \(h<2L\), le postulat de Bertrand suffit. Ainsi \(q<p\) pour \(X\) assez grand et \(p-q=D-o(D)\).

Comptons les termes \(>h\) entre les rangs \(R(q)+1\) et \(R(p)\) inclus. Appelons ce nombre \(N\).

**Minoration.** Au moins \(p-q-H_p\) éléments de \((q,p]\) sont présents au rang \(R(p)\). Au rang \(R(q)\), ceux qui étaient déjà présents se répartissent entre au plus \(\pi(\sqrt q)\) excursions ordinaires et au plus \(\pi(p/2)-\pi(q/2)\) doubles de premiers. Ce dernier nombre est \(o(D)\). En effet, la proportion de premiers tend uniformément vers zéro dans les intervalles de longueur tendant vers l'infini. Un crible par les premiers jusqu'à une borne fixe, suivi d'un passage à la limite sur cette borne, suffit. Comme \(\sqrt X=o(D)\), on obtient
\[
N\ge 5D/6-o(D). \tag{7}
\]

**Majoration.** Juste après \(q\), notons \(s_1,\ldots,s_b,h\) les entiers \(\le h\) encore absents, dans leur futur ordre de passage. Chacun des \(s_i<h\) est joué avant \(p\), par définition de \(h\), tandis que \(h\) reste absent au rang \(R(p)\). On a \(b\le H_q\le K\). Ces \(b+1\) nombres sont dans un intervalle de longueur \(W=h-m(q)\le D\). Le premier choix après \(q\) est \(2q\). Le suivant est le plus petit absent jusqu'à \(h\), car chaque valeur encore disponible \(\le h<q\) a avec \(2q\) un PGCD au plus 2, différent de \(q\). Le cas \(q=2\) ne survient pas pour cette suite de records.

Après \(s_i\), posons \(d_i=\gcd(s_i,s_{i+1},\ldots,s_b,h)\). Une série de termes \(>h\), avant le prochain terme \(\le h\) ou la fin du bloc, a longueur au plus \(1+\Omega(d_i)\), où \(\Omega\) compte les facteurs premiers avec multiplicité. Pour le premier choix de la série, le PGCD entrant en \(s_i\) doit être \(d_i\). Pour deux choix successifs de la série, le nouveau PGCD divise le précédent strictement. En effet, si \(z\) suit \(y\), ce nouveau PGCD divise \(y\) et, pour que le choix suivant dépasse encore \(h\), il divise aussi chacune des valeurs encore en attente. Il divise donc le PGCD entrant en \(y\), et la règle impose qu'il en diffère.

Les \(d_i\) forment une chaîne pour la divisibilité : \(d_i\mid d_{i+1}\). S'il reste \(u\) indices \(i\) avec \(\Omega(d_i)\ge j\), ceux-ci forment un suffixe. Les \(u\) valeurs correspondantes **et \(h\)** sont des multiples distincts du premier \(d_i\) de ce suffixe, lequel est au moins \(2^j\). D'où \(u\,2^j\le W\). En sommant par niveaux,
\[
\begin{aligned}
N
 &\le 1+b+\sum_{j\ge1}\min(b,\lfloor W/2^j\rfloor)\\
 &\le 1+3b+W/4\\
 &\le 3D/4+o(D).
\end{aligned}\tag{8}
\]
La deuxième ligne compte les niveaux 1 et 2 pour au plus \(b\) chacun, puis utilise \(\sum_{j\ge3}2^{-j}=1/4\). Le 1 initial compte le double de \(q\).

Les bornes (7) et (8) sont incompatibles puisque \(5/6-3/4=1/12>0\). Il ne peut donc exister de suite avec \(D/L\to\infty\). Ceci établit (1).

## 4. Retour au graphique

L'identité de rang des préliminaires donne \(R(p)=p+\pi(p)-1-\pi(p/2)+E_p-H_p=p+p/(2\log p)+o(p/\log p)\). Le rang de \(2p\) vaut \(R(p)+1\), d'où la formule supérieure de (2). Pour \(p<P\) premiers consécutifs et \(R(p)\le n<R(P)\), le théorème quantitatif des nombres premiers assure \(P-p=o(p/\log p)\). Le rang \(n\) vérifie donc la même approximation que \(R(p)\). Si \(a_n\) est ordinaire, alors \(m(p)\le a_n\le P+o(P/\log P)\). La borne inférieure provient de la définition de \(m(p)\), la borne supérieure du crible de la partie 3 des préliminaires. En appliquant (1), on obtient \(a_n=p+o(p/\log p)=F(n)+o(n/\log n)\), comme annoncé.

## Contrôle numérique distinct de la démonstration

Sur 30 millions de termes générés par la règle d'origine, le retard maximal observé vaut 9, au premier \(2\,279\,413\). Au premier \(301\,363\), le nombre \(301\,360\) a déjà été dépassé par les deux premiers \(301\,361\) et \(301\,363\). Le calcul exclut donc un raccourci possible qui aurait limité à un seul premier chaque dépassement. Les 75 000 termes de référence de l'OEIS ont servi à vérifier le générateur. [Programme](experience.py) · [Relevé numérique](retard-30M.json) · [Table OEIS](https://oeis.org/A127202/b127202.txt)

Le contrôle des blocs a retrouvé les 87 cas de ce préfixe pour lesquels le premier \(q>m(p)\) précède strictement \(p\). La première ligne de (8) tient dans chacun. Un seul bloc observé réunissait les hypothèses de (3) avec un ensemble persistant de PGCD puissance de premier. Un contrôle combinatoire complémentaire a testé les exclusions de motifs NNN et NMN sur 94 537 configurations locales admissibles de quatre entiers entre 1 et 18, pour huit puissances de premiers. Ces essais ciblent les erreurs de signe, de bord et de comptage. L'implication asymptotique repose sur les arguments des parties 1 à 4. [Vérificateur](verifier_blocs.py) · [Sortie complète](audit-blocs.json)
