# A combinatorial proof of the recurrence for 132-avoiding involutions (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Let $[n]=\{1,\ldots,n\}$, and let $a_n$ count the involutions of $[n]$ avoiding 132 in the $\mathcal I$-containment order of [Fang, Hamaker and Troyka (2020)](https://arxiv.org/pdf/2009.00079v1#page=10), Definition 1.1. In this order, containment is defined by deletion of a 2-cycle, deletion of a fixed point, or contraction of an adjacent 2-cycle to a fixed point, followed by relabeling the surviving positions in increasing order. This is not ordinary permutation-pattern avoidance. The empty involution is counted for $n=0$.

On p. 10 of the preprint, Eq. (4.2), and p. 11 of the [2022 published paper](https://doi.org/10.37236/10155), Eq. (3), the authors explicitly ask for a combinatorial proof of the known recurrence


$$
2a_n=3a_{n-1}+(n-1)a_{n-2}-(n-1)a_{n-3},\qquad n\ge3,
$$


with $a_0=a_1=1,\ a_2=2$.

## Labeled tilings

Proposition 4.2 of the source shows that the smaller entries of the $k$ transpositions of such an involution are the first $k$ positions. The remaining positions consist of the larger entries of the transpositions and the fixed points in arbitrary order, with an arbitrary bijective pairing between the smaller and larger entries.

Let $\mathcal T_n$ denote monomer-domino tilings of a line of $n$ unit cells, with the $k$ dominoes labeled bijectively by $[k]$ and all monomers unlabeled. Read the involution after its first $k$ positions: replace every fixed point by a monomer, and every larger entry of a transposition by a domino labeled by its smaller entry. Conversely, count the $k$ dominoes of a tiling and create the initial $k$ smaller entries; assign the remaining positions in increasing order to a fixed point or the partner of the indicated label according to the tile. These operations are inverse and by the known characterization yield $|\mathcal T_n|=a_n$.

## Double counts

For $n\ge1$, write $b_n$ for the number of tilings of length $n$ ending in a domino. For $j\ge0$, write $R_j$ for the number of tilings of length $j$ with one distinguished monomer. Removing a final monomer gives


$$
b_n=a_n-a_{n-1}.\tag{1}
$$



For $n\ge2$, take a tiling $T\in\mathcal T_{n-2}$ with $k$ dominoes and $r$ monomers. Appending a domino permits $k+1$ choices of its label: insert the chosen label into the existing order of labels, incrementing by one those old labels at least as large as the new label. Color the new domino in either of two colors. Alternatively mark one of the existing $r$ monomers. The two classes of choices yield $2(k+1)+r=n$ objects for each $T$, since $2k+r=n-2$. Both constructions are reversible, including the relabeling when the final domino is removed, so


$$
2b_n+R_{n-2}=n a_{n-2}.\tag{2}
$$



For $n\ge3$, take a tiling $T\in\mathcal T_{n-3}$ with $k$ dominoes and $r$ monomers. Inserting a distinguished monomer in a gap between tiles, including either outer gap, gives $k+r+1$ choices. Alternatively append a domino with one of $k+1$ possible labels. The total is $2k+r+2=n-1$ choices. The distinguished monomer or the final domino and its label can be removed to undo the constructions. Thus


$$
R_{n-2}+b_{n-1}=(n-1)a_{n-3}.\tag{3}
$$


In particular, multiple adjacent monomers cause no ambiguity because the location of the distinguished one is part of the object.

Subtract (3) from (2) to get $2b_n-b_{n-1}=n a_{n-2}-(n-1)a_{n-3}$. Now use (1) at $n,n-1$ to obtain the desired recurrence. At $n=3$ the construction uses the empty tiling, which has one gap. The initial values follow directly from the tiling definition.

## Prior and scope

The explicit sum and recurrence were already known: [Han, 2019, Eq. (7.7)](https://arxiv.org/pdf/1906.00103v2#page=26) establishes the recurrence analytically and credits Barry and Mathar; [Pan and Zeng, 2021, Remark 5](https://doi.org/10.1016/j.jcta.2021.105445) give a combinatorial proof of the explicit sum using André paths and distinguish it from Han's proof. The contribution is precisely the requested combinatorial derivation of the recurrence. The tiling bijection uses the source's known Proposition 4.2, not a new classification or enumeration.

## AI Usage

OpenAI Dot identified the source question, developed the marked-tiling proof, and drafted the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently verified the exact original question, the two double counts, their inverse operations and boundary cases, and the principal prior attributions.
