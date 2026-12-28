# Exactly Finite-to-One Selfmaps of Solenoids (2018)

## Question and theorem

Jan P. Boroński, [*Problems on Degree of Homogeneity, Dynamics, and Mapping Properties*, in *Problems in Continuum Theory in Memory of Sam B. Nadler, Jr.*](http://topology.nipissingu.ca/tp/reprints/v52/tp52020.pdf#page=10), Topology Proceedings 52 (2018), p. 289, Question 23, final sentence, asks which multiplicities occur for an ordinary $P$-adic solenoid, following the corresponding pseudo-solenoid questions.

**Theorem.** For any infinite sequence $P=(p_1,p_2,\ldots)$ of primes and integer $k\ge1$, the solenoid $\Sigma_P$ admits a continuous map with exactly $k$ points in every fiber if and only if $k$ is odd or $2$ occurs only finitely often in $P$.

## Path components

Write $\mathbb T=\mathbb R/\mathbb Z$ additively, $Q_0=1$ and $Q_j=p_1\cdots p_j$. Realize $\Sigma_P$ by sequences $x=(x_0,x_1,\ldots)$ such that $x_{j-1}=p_jx_j$ in $\mathbb T$. The injective continuous homomorphism

$$
\iota(t)=(t+\mathbb Z,t/Q_1+\mathbb Z,t/Q_2+\mathbb Z,\ldots)
$$

has image $L$ equal to the path component of zero. The first coordinate of any path from zero lifts to a real path from zero. Its $j$th coordinate differs from this real lift divided by $Q_j$ modulo $\mathbb Z$ by a continuous function into the finite group of $Q_j$th roots of zero. The difference starts at zero and is constant. The other path components are the cosets of $L$. The subgroup $L$ is proper: the fiber over $x_0=0$ is uncountable, with at least two choices at every inverse-limit stage, but $L$ meets it only in the countable set $\iota(\mathbb Z)$.

## Existence

For odd $k=2q+1$, let $G$ be the continuous real function affine between successive knots

$$
G(j+i/k)=
\begin{cases}j,&i\text{ even},\\j+1,&i\text{ odd},\end{cases}
\qquad j\in\mathbb Z,\quad 0\le i\le k.
$$

Shared endpoints are consistent and $G(t+1)=G(t)+1$. Every noninteger level in $(j,j+1)$ has precisely one preimage in each of the $k$ affine pieces of $[j,j+1]$. At the integer level $j$, the odd knots in $[j-1,j]$ and the even knots in $[j,j+1]$ each give $q+1$ preimages, with exactly the common point $j$ counted twice. There are no other preimages. Thus this fiber also has cardinality $2(q+1)-1=k$.

The continuous function $D(t)=G(t)-t$ is one-periodic. Define

$$
F_k(x)=x+\iota(D(s)),\qquad s+\mathbb Z=x_0.
$$

This is well-defined and continuous, and preserves each coset of $L$. On the coset parametrized by $t\mapsto x+\iota(t)$, the real-coordinate map is $t\mapsto t+D(s+t)=G(s+t)-s$. There are exactly $k$ preimages of every point.

If $2$ occurs finitely often, write $k=2^v\ell$ with $\ell$ odd. Multiplication by $2^v$ is onto, since its dual is injective. The kernel has precisely $2^v$ elements: after the last occurrence of $2$, bonding maps are bijections on the subgroup of $2^v$th roots of zero in $\mathbb T$. A choice at a tail coordinate determines all later and earlier coordinates uniquely. Composing multiplication by $2^v$ with $F_\ell$ proves the assertion.

## Necessity

Suppose $2$ occurs infinitely often. Translate the range of an exactly $k$-to-one map $f$ so $f(0)=0$. We generalize the parity proof of [Aarts–Fokkink (2003), Theorem 1 and Lemmas 5 and 7](https://dml.cz/bitstream/handle/10338.dmlcz/119424/CommentatMathUnivCarolRetro_44-2003-4_14.pdf), which treats the dyadic solenoid. [Scheffer's theorem (1972)](https://doi.org/10.1090/S0002-9939-1972-0301130-8) gives a homotopy from $f$ to a group homomorphism $h$. Subtract $h$ throughout, starting at zero. Its first-circle coordinate lifts continuously to a real function over $\Sigma_P\times[0,1]$ by uniformly subdividing time so increments lie in $(-1/4,1/4)+\mathbb Z$, and successively adding their unique continuous real representatives. Compactness gives a finite subdivision. For each $x$, the finite-root argument for paths identifies every higher coordinate with that of $\iota$ of the real lift. At the endpoint,

$$
f(x)=h(x)+\iota(\varphi(x))
$$

for a continuous bounded real function $\varphi$. Necessarily $h\ne0$, otherwise $f$ has image in the proper subgroup $L$.

The dual group of $\Sigma_P$ is $A=\bigcup_{j\ge0}Q_j^{-1}\mathbb Z\subset\mathbb Q$. Its endomorphisms are multiplication by rationals because their value at 1 determines their value at every rational in $A$ after clearing denominators. Thus $h^*$ is multiplication by a nonzero rational $r=a/b$, injective, and $h$ is onto. Since $aA\subseteq rA$ and $A/aA$ is the increasing union of cyclic subgroups of order dividing $|a|$, the quotient $A/rA$ is finite. By duality, $d=|\ker h|=|A/rA|$. Infinitely many occurrences of 2 imply $A=2A$, so doubling on the finite quotient is surjective and $d$ is odd.

On $L$, character evaluation gives $h(\iota(t))=\iota(rt)$; consequently each coset of $L$ maps bijectively to a coset of $L$ under $h$, and different elements of $\ker h$ are in different cosets. For fixed $y+L$ choose $h(x)=y$. Its inverse image under $h$ consists exactly of $x+z+L$, $z\in\ker h$ (subtract the unique element of $L$ accounting for $h(u)-y$ for a point $u$ in the inverse image). Since $f-h$ takes values in $L$, these are precisely the source cosets for $f$ on this target coset. The real-coordinate restrictions are

$$
g_z(t)=rt+\varphi(x+z+\iota(t)),\qquad z\in\ker h.
$$

Each has opposite infinite limits at $\pm\infty$ because $\varphi$ is bounded, so is onto. Its fibers are finite by the global exactly-$k$-to-one assumption.

For a continuous real map with opposite infinite end limits and finite fibers, all but countably many levels have odd fiber cardinality. Every local extremum value is the maximum or minimum on a closed rational-ended interval containing an extremum in its interior, so such values are countable. At any other level every preimage is isolated and is a sign crossing, since otherwise it is a local extremum. The opposite signs at the two ends of the line give an odd number of crossings. Apply this to all finitely many $g_z$, choosing $s$ outside the union of their countable exceptional level sets. Then the target $y+\iota(s)$ has an odd number of preimages on each of $d$ cosets, an odd number of cosets, hence $k$ is odd. This proves necessity.

## Related Work and scope

[Dębski (1992), p. 282 Corollary 1 and the following remark](https://matwbn.icm.edu.pl/ksiazki/fm/fm141/fm14137.pdf#page=6) covers the exact $k=2$ dichotomy, with a stronger negative result for arbitrary target spaces. [Charatonik–Pellicer Covarrubias (2002)](https://doi.org/10.1090/S0002-9939-01-06296-7) and [Aarts–Fokkink (2003)](https://dml.cz/bitstream/handle/10338.dmlcz/119424/CommentatMathUnivCarolRetro_44-2003-4_14.pdf) give the full dyadic case. The general necessity here uses their same parity mechanism. The periodic fold proves existence for every odd $k$ and every prime type, e.g. $k=3$ on the constant type $p_j=3$. This distinguishes the classification from the known coprimality restriction for self-coverings. The source attributes this problem family to the 2014 work of [Boroński and Sturm](https://doi.org/10.1016/j.topol.2013.10.024); the exact ordinary-solenoid wording is directly verified in 2018. The pseudo-solenoid parts of Question 23 and Question 24 are not claimed.

## AI Usage and Reviewers

OpenAI Dot developed the folding construction, proof, and literature comparison. A separate OpenAI Dot researcher independently reviewed the mathematical proof, source statement, and relevant prior work.
