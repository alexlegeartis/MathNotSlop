# Artinian rings whose nonunits are products of idempotents (2019)

Alexey Kravatskiy

An associative nonzero unital left or right Artinian ring has every nonunit expressible as a finite product of idempotents precisely when it is a simple Artinian ring, a finite Boolean ring, or a two-by-two triangular ring with both diagonal fields equal to $\mathbb F_2$ and a finite-dimensional off-diagonal vector space. The semisimple cases follow from earlier results; the radical classification answers Question 7 of Jain and Leroy (2019).

## Problem
Jain and Leroy ([JL](https://people.ohio.edu/jain/Survey%20Article%20CMS%202019-Jain-Leroy.pdf#page=16), p.~72, Question (7)) ask for the structure of an Artinian ring in which every nonunit is a product of idempotents. Rings below are associative and unital, and a product means a finite product. 

## Result
**Theorem.** A nonzero left or right Artinian ring $R$ has every nonunit expressible as a product of idempotents if and only if it is isomorphic to one of the following disjoint types:

- $M_n(D)$, $n\ge1$, where $D$ is a division ring;
- $\mathbb F_2^k$, $k\ge2$;
- $\begin{pmatrix}\mathbb F_2&M\\0&\mathbb F_2\end{pmatrix}$, where $M$ is a nonzero finite-dimensional $\mathbb F_2$-vector space.

The triangular ring uses the ordinary matrix multiplication with scalar actions on $M$. If the zero ring is admitted, it is an additional vacuous case.

**Proof.**
Call the asserted factorization property $P$. If an invertible element $a$ equals $e_1\cdots e_m$ with idempotent factors, then $e_1a=a$, so $e_1=1$; induction gives $a=1$. If $a\ne1$ is such a product, deleting leading identity factors gives a proper idempotent $e$ satisfying $ea=a$. Property $P$ descends to unital quotients, since a preimage of a nonunit cannot be a unit.

Let $J$ be the Jacobson radical. The standard structure theorems for either one-sided Artinian condition give nilpotence of $J$, a semisimple quotient 


$$
R/J\simeq\prod_{\ell=1}^{k}M_{n_\ell}(D_\ell),
$$


and a complete orthogonal family of idempotents lifting the primitive diagonal matrix idempotents. For each such lift $p$, the corner $pRp=\{prp:r\in R\}$ has a division-ring quotient with nilpotent kernel $pJp$. Its only idempotents are $0,p$: an idempotent with zero residue is nilpotent and therefore zero, and if its residue is the identity the same argument applies to its complement. 

### The quotient.

If $k\ge2$, place any unit $u$ of one factor in that component and zero in another to obtain a nonunit of $R/J$. Its factorization implies $u=1$. Hence every simple factor has trivial unit group. For matrix size greater than one, $I+e_{12}$ is a nonidentity unit, and a division ring with trivial unit group has two elements. Thus $R/J=\mathbb F_2^k$ in the multifactor case.

### Diagonal radical corners.

For a primitive lift $p$ put $q=1-p$. If $0\ne j\in pJp$, the element $a=q+j$ is a nonunit, as seen in the quotient. Choose a proper idempotent $e$ with $ea=a$. Right multiplication by $q$ gives $eq=q$, so in the $q,p$ corners,


$$
e=\begin{pmatrix}q&x\\0&y\end{pmatrix},\qquad y^2=y.
$$


If $y=p$, the off-diagonal idempotence equation is $x+x=x$; therefore $x=0$ and $e=1$, a contradiction. Hence $y=0$. Compressing $ea=a$ by $p$ on both sides gives $j=yj=0$, again a contradiction. Thus $pJp=0$ for every primitive lift, including the case $p=1$.

### One simple quotient factor.

Suppose $R/J=M_n(D)$, with diagonal lifts $p_i$. For $i\ne j$ lift the matrix units to $x\in p_iRp_j$ and $y\in p_jRp_i$. Then $xy=p_i,\ yx=p_j$, because the respective differences lie in zero diagonal radical corners. For $z\in p_iJp_j$, we have $zy=0$ and hence $z=(zy)x=0$. The decomposition $J=\bigoplus_{i,j}p_iJp_j$ now gives $J=0$.

### Three or more quotient factors.

Suppose $R/J=\mathbb F_2^k$ and let $p_i$ lift the coordinate idempotents. Then $p_iRp_i=\mathbb F_2p_i$ and $p_iRp_j=p_iJp_j$ for $i\ne j$. Fix $\ell$. For $j\in J$, the element $(1+j)(1-p_\ell)$ annihilates $p_\ell\ne0$ on the right, so is a nonunit. Its image modulo the two-sided ideal $Rp_\ell R$ is the unit $1+\bar j$, which is a product of idempotents and therefore the identity. Consequently


$$
J\subseteq\bigcap_{\ell=1}^k Rp_\ell R.
$$


Here $Rp_\ell R$ denotes finite sums of elements $rp_\ell s$. If $k\ge3$, choose $\ell\notin\{i,j\}$ for each pair $i\ne j$. We obtain


$$
p_iJp_j\subseteq (p_iRp_\ell)(p_\ell Rp_j)\subseteq J^2.
$$


Since diagonal radical corners vanish, $J=J^2$. Nilpotence gives $J=0$.

### Exactly two quotient factors.

Write $M=p_1Jp_2,\ N=p_2Jp_1$. We have $J=M\oplus N$ and $J^2=0$, since off-diagonal products either vanish by orthogonality or lie in diagonal radical corners. The ring is the additive direct sum of the two $\mathbb F_2$ diagonal corners and $M,N$, with characteristic two. Its elements can be written $(r,s,m,n)$, with multiplication


$$
(r,s,m,n)(r',s',m',n')=(rr',ss',rm'+ms',sn'+nr').
$$


Every vector subspace of $M$ or $N$ is a two-sided ideal; therefore both spaces have finite dimension by the Artinian hypothesis. Idempotents with residues $(0,0)$, $(1,1)$ are only $0,1$, respectively. Every element with residue $(1,0)$ or $(0,1)$ is idempotent.

If both $M,N$ are nonzero, choose $m,n\ne0$. The nonunit $(0,0,m,n)$ cannot be a product of idempotents. Indeed, delete identity factors; zero factors are impossible. Both nonzero proper residue types must occur to yield zero residue. At the first change of residue type from $(1,0)$ to $(0,1)$, the partial product lies in $M$; in the opposite order it lies in $N$. This follows immediately from the displayed multiplication. Since each direction is a two-sided ideal, later products stay in that direction, and cannot have both components nonzero. Thus at least one space vanishes. If both vanish the ring is Boolean; otherwise exchange the corner labels if necessary to obtain type 3.

### Sufficiency.

For $M_n(D)$ the assertion is the classical singular-matrix factorization theorem of Laffey ([Laffey](https://doi.org/10.1080/03081088308817567)), valid for arbitrary division rings (also ([JL](https://people.ohio.edu/jain/Survey%20Article%20CMS%202019-Jain-Leroy.pdf#page=16), Theorem 6)); for $n=1$ the only nonunit is zero. Boolean rings have every element idempotent. In type 3 the units are exactly the elements with both diagonal entries one. If exactly one diagonal entry is one, the element is idempotent. Each remaining element factors as


$$
\begin{pmatrix}0&m\\0&0\end{pmatrix}
 =
 \begin{pmatrix}1&m\\0&0\end{pmatrix}
 \begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$


Both factors are idempotent. The three types are Artinian on both sides, completing the proof.
∎

## Relation to earlier work
The semisimple classification is already implicit in the exact description of the idempotent-generated monoid of semisimple rings by Cossu and Tringali ([CT](https://arxiv.org/abs/2108.12379), Remark 5.11). Alahmadi, Jain and Leroy ([AJL](https://arxiv.org/abs/1302.0602), Theorem 9) obtain a related local matrix-ring obstruction; Alahmadi, Jain, Leroy and Sathaye ([AJLS](https://doi.org/10.13001/1081-3810.2948), Proposition 2.7) establish factorization for strictly upper triangular matrices. The classification above completes the radical case for arbitrary Artinian rings, rather than assuming a matrix or triangular form in advance. The regular-ring questions in ([JL2025](https://arxiv.org/abs/2407.12231)) have a different scope. The same necessity argument with nilpotent radical and semisimple Artinian quotient works for semiprimary rings, allowing arbitrary vector-space dimension in type 3.

## AI Usage
OpenAI Dot developed the proof and prepared the exposition.
## AI Reviewers
A different OpenAI Dot research agent independently checked the complete proof, the precise historical statement and scoped priority.
