# Pairwise union areas do not order total union areas of translated squares (Capoyleas–Pach, 1991)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1762

Alexey Kravatskiy

Research led by OpenAI Dot

First published 26 December 2026; revised 31 December 2026.

## Abstract

We disprove the proposed comparison of total union areas of axis-parallel unit squares by their corresponding pairwise union areas, answering the question of Capoyleas and Pach (1991) for distinct pairs. A strict reversal is possible with three squares and rational coordinates, and cannot occur with fewer squares. Even equality of all pairwise union areas fails to determine the total union area, including arbitrarily near coincident squares.

## The question

Capoyleas and Pach ([§4, p. 57](https://cccg.ca/proceedings/1991/paper14.pdf#page=4)) ask, after discussing the maximum-norm analogue of their perimeter theorem, whether two collections of axis-parallel unit squares $S_1,\ldots,S_n$ and $S'_1,\ldots,S'_n$ satisfying 

$$
|S_i\cup S_j|>|S'_i\cup S'_j|
$$

for every corresponding pair must also satisfy 

$$
\left|\bigcup_{j=1}^n S_j\right|>
\left|\bigcup_{j=1}^n S'_j\right|.
$$

Here $|\cdot|$ is planar Lebesgue area; see the [original question](https://cccg.ca/proceedings/1991/paper14.pdf#page=4). The printed phrase "for all $i$ and $j$" needs the distinct-pair convention: if $i=j$ is included, the strict hypothesis is impossible for a nonempty family, since each square has area one. We address the intended comparison for $i\ne j$, with $n\ge2$.

This is not a distance comparison between centers. The preceding Theorem 5 in the same paper shows that the distance-based Kneser–Poulsen comparison already fails for two translates of a nonelliptic norm ball. The question here replaces that metric premise with a comparison of the areas themselves.

**Theorem 1.** There are two collections of three distinct axis-parallel unit squares for which every corresponding pairwise union has strictly larger area in the second collection, but the total union has strictly smaller area. Three is the minimum number for a strict reversal.

Moreover, in every neighborhood of a coincident triple there are two triples of distinct unit squares with equal corresponding pairwise union areas and unequal total union areas, and there are two triples with a strict reversal.

## A rational counterexample

Temporarily use squares of side $14$, with lower-left corners 

$$
A:\ (0,0),(1,7),(9,6),\qquad
B:\ (0,0),(4,5),(11,2).
$$

We take closed squares; their boundaries have zero area, so this choice does not affect the comparisons. The area of the common intersection of any subfamily is the product of its two coordinate overlap lengths (or zero if an overlap is empty). The following table gives the areas for the three pairs and the triple: 

$$
\begin{array}{c|rrr|r}
&01&02&12&012\\\hline
A&13\cdot7&5\cdot8&6\cdot13&5\cdot7\\
B&10\cdot9&3\cdot12&7\cdot11&3\cdot9
\end{array}
$$

Every pairwise intersection is strictly smaller for $B$, hence every corresponding pairwise union is strictly larger for $B$. But inclusion–exclusion gives 

$$
\begin{aligned}
|{\textstyle\bigcup} A|&=588-91-40-78+35=414,\\
|{\textstyle\bigcup} B|&=588-90-36-77+27=412.
\end{aligned}
$$

Divide all lengths by $14$ to obtain the desired unit squares. The strict gap in total union areas is $1/98$. The squares in each collection are distinct. With two squares the pairwise union is the total union; with one square or the empty family the total areas are equal. Thus three squares are necessary for the strict reversal.

## Failure arbitrarily close to coincidence

We next show that even knowing the three pairwise union areas exactly leaves room to vary the total union area. Consider unit squares with lower-left corners 

$$
(0,0),\quad(a,c+d),\quad(a+b,c),
\qquad a,b,c,d>0,\quad a+b,c+d<1.
$$

Their horizontal coordinates are strictly increasing, so the squares are distinct. Set 

$$
A_0=1-a,\quad B_0=1-b,\quad C_0=1-c,\quad D_0=1-d.
$$

The pairwise intersection areas in the order $01,02,12$ and the triple intersection are 

$$
\begin{aligned}
r_1&=A_0(C_0+D_0-1),&r_2&=(A_0+B_0-1)C_0,\\
r_3&=B_0D_0,&t&=(A_0+B_0-1)(C_0+D_0-1).
\end{aligned}
$$

The pairwise union areas are $2-r_i$, and the total area is $3-r_1-r_2-r_3+t$. Thus it suffices to hold the three $r_i$ fixed while changing $t$.

Impose $A_0=bk$, $C_0=dk$, with $k>1$. Then 

$$
r_1=r_2=bd\,k(k-1),\qquad t=bd(k-1)^2.
$$

Start with $a=b=c=d=s$ for $0<s<1/2$, and put $u=1-s$ and $R=(1-s)(1-2s)$. In this configuration $r_1=r_2=R$, $r_3=u^2$, and $k=u/s>1$.

For a small positive parameter $v$, set 

$$
B_0=u+v,\quad D_0=\frac{u^2}{u+v},\quad
b=1-B_0,\quad d=1-D_0.
$$

This keeps $r_3=B_0D_0=u^2$. To keep the other two pairwise overlaps fixed, choose the unique root 

$$
k_v=\frac{1+\sqrt{1+4R/(bd)}}{2}>1
$$

of $bd\,k_v(k_v-1)=R$, and put $a=1-bk_v$, $c=1-dk_v$. At $v=0$ these are exactly the starting coordinates; all four coordinates are continuous near zero since $u+v$ and $bd$ are positive there. Thus for sufficiently small $v>0$ the original strict admissibility conditions persist.

The remaining degree of freedom changes the triple intersection. Indeed, 

$$
B_0+D_0-2u=\frac{v^2}{u+v}>0,\qquad
bd=1+u^2-B_0-D_0,
$$

so $bd$ strictly decreases from $s^2$. Since $k\mapsto k(k-1)$ strictly increases for $k>1$, we have $k_v>u/s$. The triple intersection is 

$$
t=R\frac{k_v-1}{k_v},
$$

which strictly increases. The three pairwise union areas remain equal to those of the starting configuration, while the total area increases.

Given $\varepsilon>0$, choose $0<s<1/2$ with $2s<\varepsilon$, then $v>0$ so small that $a+b,c+d<\varepsilon$ as well as the strict admissibility conditions. All the corner coordinates in both triples then have absolute value less than $\varepsilon$. Translation gives the same conclusion near any coincident triple.

Finally dilate all four displacements of the smaller-total-area triple by $1+w$, leaving the side length one, where $w>0$ is sufficiently small. The strict admissibility and neighborhood bounds persist, and the total area remains strictly smaller by continuity of the displayed formulas. Each pairwise overlap decreases strictly, because its two positive coordinate gaps increase while remaining less than one. Hence each corresponding pairwise union strictly increases. This proves the claimed strict reversal in an arbitrarily small neighborhood.

## Related work

The pairwise area hypothesis is distinct from the Euclidean center-distance comparisons in the planar Kneser–Poulsen theorem of Bezdek and Connelly ([Bezdek and Connelly](https://doi.org/10.1515/crll.2002.101)). No counterexample to that theorem is claimed. We use the explicit question in the 1991 Canadian Conference text of Capoyleas and Pach; the corresponding DIMACS publication (pp. 67–76, [doi:10.1090/dimacs/006/04](https://doi.org/10.1090/dimacs/006/04)) has not been inspected.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/geometry/capoyleas-pach-unit-square-pairwise-unions/lean) verifies the areas as actual Lebesgue measures of closed squares in the real plane, including rectangle intersections, inclusion–exclusion, the rational witness and its exact gap, minimality, and the two local constructions with distinct squares. It also checks the impossibility of the literal diagonal hypothesis for nonempty families. No additional mathematical premises are required beyond the usual original definitions and library theorems.

## AI Usage

OpenAI Dot located the source, found the small rational witness by exact integer search, and developed the local nonidentification proof. It subsequently formalized these arguments, replacing the original exponential perturbation with the rational reciprocal deformation above.

## AI Reviewers

A separate AI reviewer checked the source and original proof. A subsequent independent AI reviewer checked the revised argument, its interpretation of the original comparison, and the formal statements, and replayed all nine Lean modules. No human expert review is claimed.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/capoyleas-pach-unit-square-pairwise-unions/note.pdf), the local proof uses a simpler rational perturbation instead of exponentials, and the interpretation of distinct pairs and strict reversal is explicit. The mathematical conclusions are unchanged.

## References

1. Károly Bezdek and Robert Connelly. Pushing disks apart—the Kneser–Poulsen conjecture in the plane. *Journal für die reine und angewandte Mathematik*, 553:221–236, 2002.  
   [doi:10.1515/crll.2002.101](https://doi.org/10.1515/crll.2002.101) · [arXiv:math/0108098v1](https://arxiv.org/abs/math/0108098v1)
2. Vasilis Capoyleas and János Pach. [On the perimeter of a point set in the plane](https://cccg.ca/proceedings/1991/paper14.pdf). In *Proceedings of the Third Canadian Conference on Computational Geometry*, pp. 54–57, 1991.
