# A compact one-dependent Markov chain with separated jumps (2017)

Note 165

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 15 December 2026; revised 1 January 2027

## Abstract

We prove that a stationary Markov chain on a countable compact metric space can have a continuous transition density, exact mixing after two steps from every state, and all jumps of length at least one. This answers the 2017 question of Holroyd, Hutchcroft and Levy. The construction cancels mixed moments along a forest and uses deterministic finite-field signs to ensure nonnegativity. Siyuan Li (2026) gives a related construction on a compact infinite product.

In their work on finitely dependent colorings, Holroyd, Hutchcroft and Levy [1, §9 and §11(iv), arXiv v1 pp. 40–41] ask whether there exists a stationary Markov process $(X_n)_{n\in\mathbb Z}$ on a compact metric space $(S,d)$ such that $X_0$ and $X_k$ are independent for some integer $k>0$, yet $d(X_0,X_1)\ge\varepsilon$ almost surely for some $\varepsilon>0$. The same question occurs in [the accepted manuscript](https://api.repository.cam.ac.uk/server/api/core/bitstreams/0f082b12-324c-44d3-af78-e125a1e957ee/content#page=48), §8 and §10(iii). Their Proposition 4 (arXiv v1, pp. 40--41) already gives a countable-state example with $k=2$ and separated jumps under the discrete metric, but that space is not compact. Thus the compact topology, not simply countability or finite dependence, is the main issue.

They rule out reversible chains. A finite-state solution is also impossible: on the support of the stationary law, the $k$th power of the transition matrix has identical stationary rows. Since this matrix power has rank one, the original stochastic matrix has the simple eigenvalue one and all remaining eigenvalues zero. Its trace is one, while separation forces every diagonal entry to be zero. This is the trace obstruction of Holroyd and Liggett [2, §5, arXiv v4 p. 19]; their Proposition 3 proves Schramm's more general hidden finite-state obstruction.

**Theorem 1.** There is a countable compact metric space $(S,d)$ with a full-support Borel probability $\mu$ and a Markov kernel $P(s,dt)=p(s,t)\mu(dt)$ with continuous nonnegative density, invariant probability $\mu$, and, for every starting state $s$,

$$
P^2(s,\cdot)=\mu,\qquad P(s,\{t:d(s,t)\ge1\})=1.
$$

Its stationary two-sided extension is one-dependent, and recording the color of each state gives a stationary one-dependent proper coloring of the integers with finitely many colors.

*Proof.* Longla [4, Proposition 6.1] relates exact finite dependence to nilpotence of the centered transition operator for absolutely continuous copulas. We use a direct finite-support version of the argument: we need a centered density of the form $p(s,t)=1+\langle F(s),G(t)\rangle$. If each coordinate of $F$ and $G$ is centered and all mixed coordinate moments of $G$ and $F$ vanish, the two-step density is one. To make the density zero on every same-color pair, we will start with opposite signed root vectors and add orthogonal pairs of edge vectors. A finite-dimensional version cannot work: it would make the trace of the mixed covariance both zero and $-1$. A forest lets the cancellation occur at each fixed coordinate while the traces of increasing truncations retain a boundary contribution.

**States and features.** Let $B=\mathbb F_2^6$, with the usual dot product modulo two, and write $\epsilon(a)=(-1)^a$ for $a\in\mathbb F_2$. Put $L_l=B^{9+l}$, $D_l=|L_l|=64^{9+l}$, $q_l=(6\,2^{\lfloor l/3\rfloor})^{-1}$ and $\lambda_l=2/D_l$. Each successive block of three levels has total mass $2^{-r-1}$, $r=0,1,\ldots$, so $\sum_{l\ge0}q_l=1$; also $64\lambda_{l+1}=\lambda_l$. A point at layer $l$ is $(z,e)\in X_l=L_l\times\mathbb F_2$. Its Walsh character indexed by $a\in L_l$ is

$$
\chi_a(z,e)=\epsilon(e)\prod_{r=0}^{8+l}\epsilon(a_r\cdot z_r).
$$

All these characters are centered because of $e$; their products have mean $1_{a=a'}$ by finite Walsh orthogonality.

A color is a quintuple $i=(g,\eta,b,\sigma,r)$, where $g,\eta,\sigma\in\mathbb F_2$, $b\in B$, and $r\in R=\mathbb F_2^5\times B^7$. The ordinary root label $a(i)\in L_0$ is obtained by concatenating the block $b$, the block given by $\eta$ followed by the five-bit component of $r$, and the seven remaining blocks. Hence $(\eta,b,r)$ ranges bijectively through $L_0$. The signed root vector is $f_i=\epsilon(\sigma)e_{g,0,a(i)}$. There are $4D_0$ colors in total and $|R|=D_0/128$.

Let the point space be the one-point compactification $W$ of the disjoint union of the finite sets $X_l$. The disjoint union is countably infinite. Choose an injection $\phi:\coprod_l X_l\hookrightarrow\mathbb N$, send each point $a$ to $1/(1+\phi(a))$ and add $0$ as the limit point. Infinitude makes $0$ an accumulation point, and every neighborhood of $0$ contains all but finitely many of the points, so the resulting subset of the real line is compact. Each point other than zero is isolated, and those points are dense. A state consists of a color and a point of $W$. Embed colors injectively in the nonnegative integers and give their product with $W$ the maximum metric. Different colors have distance at least one; the space is compact and countable. Give every color probability $1/(4D_0)$ independently of the point; put mass $q_l$ uniformly on $X_l$, and zero mass on the extra point. This defines a full-support probability $\mu$.

Create two forests, with groups $g=0,1$. Their vertices are $(g,l,a)$, $a\in L_l$, and each parent has the 64 children $(g,l+1,(a,b))$ with $b\in B$. For a color $i$ use edges in the opposite forest $g+1$, at precisely those levels with $l\equiv\eta\pmod2$; each such edge uses the prescribed child block $b$. Thus no two active edges of one color meet. For parent and child unit vectors $e_a,e_{ab}$ let

$$
U_{ia}=e_a+\epsilon(\sigma)e_{ab},\qquad V_{ia}=e_a-\epsilon(\sigma)e_{ab}.
$$

Here and below the forest and depth are understood from $i,l,a$.

**Deterministic signs.** We now choose edge signs deterministically. Identify a six-bit block with $(x,y)\in\mathbb F_2^3\times\mathbb F_2^3$ and identify each three-bit vector with an element of $\mathbb F_8=\mathbb F_2[T]/(T^3+T+1)$. The cubic has no root in $\mathbb F_2$, hence is irreducible. For $c\in\mathbb F_8$ let $Q_c(x,y)=\langle cx,y\rangle$, where the bracket uses the three binary coordinates. If $c\ne c'$, any linear functional $\ell$ on $B$ gives

$$
\left|\sum_{v\in B} \epsilon(Q_c(v)+Q_{c'}(v)+\ell(v))\right|\le8. \tag{1}
$$

Indeed, sum over $y$ first: orthogonality makes the inner sum zero unless multiplication by $c+c'$ maps $x$ to the prescribed coefficient of $y$, in which case the sum has absolute value eight. Multiplication by a nonzero field element is bijective, so there is exactly one such $x$. This is a finite identity also checked directly on the field's eight elements.

Encode the type $(\eta,b,\sigma)$ into three three-bit vectors: the two halves of $b$, then $(\eta,\sigma,0)$. Write them $c_0(i),c_1(i),c_2(i)$. For a word $a$ define

$$
E_i(a)=\prod_{r=0}^{9+l-1}\epsilon(Q_{c_{r\bmod3}(i)}(a_r)).
$$

These signs take values $\pm1$. If two types differ, one residue class modulo three has unequal codes. At every complete such coordinate, (1) gives a factor at most 8 rather than 64 in the sum over words. Since there are at least $3+\lfloor l/3\rfloor$ of these coordinates, for arbitrary linear Walsh frequency $w\in L_l$ we have

$$
\left|\sum_{a\in L_l} E_i(a)E_j(a)\prod_r \epsilon(w_r\cdot a_r)\right|
 \le D_l\,8^{-3-\lfloor l/3\rfloor}. \tag{2}
$$

Each factor on the other coordinates is bounded by 64. When pairing a word of length $9+l$ with the extended word $(a,b)$ at the next layer, its last block contributes only a fixed sign, as does its last Walsh coordinate. Thus (2) also bounds the corresponding adjacent-layer correlation of two types. The choice of 64 children avoids a partially filled block at this step. The initial nine blocks give three complete copies of the three codes even at the root; with the geometric layer weights this makes the edge product small at level zero and forces it to decay at large levels. No random-sign existence assumption is used.

Let $A_l=\sqrt{\lambda_l/q_l}$. At a state $s=(i,(l,x))$ at an active layer define

$$
F(s)=f_i+A_l\sum_{a\in L_l}E_i(a)\chi_a(x)U_{ia},\quad
 G(s)=-f_i+A_l\sum_{a\in L_l}E_i(a)\chi_a(x)V_{ia}.
$$

At an inactive layer or the extra point the sums are absent. Each of these vectors has finite support. Any particular coordinate can vary with the point only at its own depth or the preceding one, so its first moments and mixed moments are absolutely summable under the probability law. There is no assumption of uniform square integrability in the vector norm.

**Moment cancellation.** To calculate the moments, first average over $X_l$ at fixed color. Centering of the characters removes the noise terms in each first moment; orthogonality removes every cross term involving distinct edge labels. The conditional mixed moment equals the negative root outer product plus $A_l^2$ times the sum of $V_{ia}U_{ia}^{\mathsf T}$ on the active edges. Since $q_lA_l^2=\lambda_l$, the layer weight turns this into a contribution of $\lambda_l$ per active edge. The two choices of color polarity cancel the root means. For each root the negative root covariance, summed over all colors before dividing by their number, is $-2$ on the root diagonal. For each fixed edge both choices of sign occur in exactly $|R|$ colors. Adding these two signs cancels the off-diagonal entries and contributes $2|R|\lambda_l$ at the parent and its negative at the child. At a nonroot vertex the 64 outgoing contributions cancel the one incoming contribution since $64\lambda_{l+1}=\lambda_l$. At a root the outgoing contribution is $64\cdot2|R|\lambda_0=2$, precisely cancelling the root term. Thus every coordinate of $F,G$ and every mixed moment $\int G_uF_v\,d\mu$ is zero. This argument uses finitely many terms for any fixed entry; it does not exchange an infinite trace with expectation.

**Positivity and continuity.** It remains to show that the density $p(s,t)=1+\langle F(s),G(t)\rangle$ is nonnegative, vanishes on a color square, and is continuous. For equal colors the root product is $-1$, the root and edge terms lie in opposite forests, and every $U$ is orthogonal to the corresponding $V$, with all other active edges disjoint. Thus $p=0$. For colors in different forests, the root--root and edge--edge products vanish, and only at most two root--parent terms at level zero contribute. Each has absolute value at most $A_0$, because the root vector is a signed coordinate vector and meets at most one edge. Since $A_0^2=12/64^9$, the total absolute contribution $2A_0$ is less than $1/2$.

For distinct colors in the same forest the root--edge terms vanish. If their types coincide, the edge--edge products are zero by the same orthogonality argument as for equal colors (active depths have the same parity), and the root product is in $[-1,1]$. Otherwise the root term is nonnegative: if the underlying roots differ it is zero, and if the roots coincide but types differ then only the polarity can differ, making the negative product of root signs positive. For the edge product, equal active depths $l$ have only the common parent and (when $b=b'$) the common child. Its absolute value is at most

$$
2A_l^2D_l\,8^{-3-\lfloor l/3\rfloor}
     =\frac{3}{64}\,4^{-\lfloor l/3\rfloor}. \tag{3}
$$

Adjacent active depths $l,l+1$ meet only from a child to the following parent; the matching extended word is unique. By the adjacent-layer version of (2) their contribution in absolute value is at most $A_lA_{l+1}D_l\,8^{-3-\lfloor l/3\rfloor}$, no greater than (3), since $q_l\le2q_{l+1}$ and $\lambda_{l+1}=\lambda_l/64$ imply $A_{l+1}\le A_l$. Depths farther apart have no contribution. These estimates give nonnegativity in every case and the vanishing on color squares.

For continuity truncate the construction by replacing a point at layer $l>L$ with the extra point. The resulting density depends on only finitely many isolated point labels and on the colors, hence is continuous. The root terms do not change under truncation; root--edge terms can occur only at depth zero and likewise do not change. If an edge product is removed, either it is zero (nonadjacent depths) or its smaller depth is at least $L$. By (3) the error is bounded uniformly by $(3/64)4^{-\lfloor L/3\rfloor}$, which tends to zero. The limiting density is continuous.

**The chain.** Define $P(s,dt)=p(s,t)\mu(dt)$. At a fixed endpoint a vector has finite support; centering consequently gives both the unit row integral and the unit column integral. Thus $P$ is a probability kernel and $\mu$ is invariant. Expansion in the intermediate state involves only the finite supports at the two fixed endpoints, so the centered product contribution is exactly a finite linear combination of the zero mixed coordinate moments. Therefore for all $s,t$,

$$
\int p(s,z)p(z,t)\,d\mu(z)=1,
$$

and $P^2(s,\cdot)=\mu$. Since same-color transitions have zero probability and different colors are separated by at least one, all jumps have length at least one, from every starting state.

Finally use the standard stationary Markov extension of an invariant probability and a Borel probability kernel on a Polish space; see Tong and van Handel [5, §4.1.2], [2013 author version, p. 35](https://web.math.princeton.edu/~rvan/infdim130626.pdf#page=35). Their construction applies with the second factor a singleton, since our compact metric space is Polish and $\mu$ is invariant. Concretely, the finite consecutive-interval laws $\mu(ds_m)P(s_m,ds_{m+1})\cdots P(s_{n-1},ds_n)$ are consistent when either endpoint is integrated out; their marginals give a law on the two-sided product space by Kolmogorov extension. The Markov property follows from these interval laws, and shift-invariance from stationarity. Let $A$ be an event depending on the past through time $n$ and $B$ an event depending on the future from $n+2$ on. By the Markov property the conditional probability of $B$ given the state at time $n+2$ and the earlier history is a measurable function $f$ of that state. Its mean under $\mu$ is $\Pr(B)$ by stationarity. Conditioning twice therefore gives

$$
\Pr(A\cap B)=\int_A\left(\int_S f(t)P^2(X_n,dt)\right)d\Pr
 =\Pr(A)\int_S f(t)\mu(dt)=\Pr(A)\Pr(B).
$$

This proves one-dependence, and in particular $X_0$ and $X_2$ are independent. The jump property holds simultaneously at all integer times by countable subadditivity. The color map gives a stationary one-dependent proper coloring of the integers. □

## Related work

The original repository proof, recorded on 15 December 2026, canceled moments on two binary forests using a regular simplex (from the Haar contrast matrix) and random signs. Siyuan Li [3] gives another affirmative answer using signed coordinate roots, binary forests and deterministic quadratic signs; his state space is a compact *infinite product* of finite sets. His construction has a continuous density in $[0,2]$. His first observed [repository version](https://github.com/SatoriYoukai/compact-markov-chain/commit/eb2c5e418f2336b52c061a4c758198bfa42886d7) is dated 20 December 2026, and the linked Hexagon version appeared on 21 December.

The present revision of 1 January 2027 uses signed coordinate roots and quadratic signs as in Li's proof, but retains the countable compactification of the December 15 construction. The full 64-ary layer words, the $\mathbb F_8$ block bound and direct finite-support moment cancellations differ from Li's binary product and truncation argument. The recorded dates concern repository versions, not priority of circulation; we make no assertion about dependence between the proofs.

Li's earlier [Lean development](https://github.com/SatoriYoukai/compact-markov-chain/blob/ba7ee9fcee2e440e09b9a8ae9eae3a8ba7cb36ba/lean/CompactMarkov.lean) proves a limiting kernel with positivity, color zeros and row, column and two-step integral identities under finite forest, feature and expansion hypotheses, with the concrete state realization and path construction in the paper. We do not import that development.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a18475f48f26ae297f88fb2b870455cec94d2c68/results/analysis/compact-markov-chain/lean) verifies the explicit countable compact state space, its full-support Borel probability, the continuous nonnegative density, all same-color zeros, both unit integrals, universal two-step mixing and separated jumps, without additional mathematical premises. It proves all finite-field sign identities, moment cancellations and uniform bounds. The single external input for the path extension and the full theorem is the standard two-sided stationary Markov construction for an invariant probability and Borel probability kernel on a Polish space [5, §4.1.2]. It supplies the path law and the usual conditional future-event formula, not the desired independence or jump bound; these and the color-process conclusion are proved in Lean. All 27 modules were independently replayed successfully; the 11 reported declarations use only standard Lean axioms. No claim is made that the earlier Haar/simplex or random-sign proof was also formally replayed.

## AI Usage

OpenAI Dot developed the construction and revised the proof and formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the question, argument, earlier results and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

Signed coordinate roots and deterministic finite-field block phases replace the simplex from Haar contrasts, binary branching and random signs in the original proof. The actual compact kernel is verified without external assumptions; the path law uses the standard Markov extension. The original conclusions remain unchanged. The related December 2026 proof by Li is credited. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/8f1cf23b2755caefd39057f6e96e5ac9d9cc7645/results/analysis/compact-markov-chain/note.pdf).

## References

[1] Alexander E. Holroyd, Tom Hutchcroft, and Avi Levy. Mallows permutations and finite dependence. *Annals of Probability*, 48(1):343–379, 2020. [doi:10.1214/19-AOP1363](https://doi.org/10.1214/19-AOP1363) [arXiv:1706.09526v1](https://arxiv.org/abs/1706.09526v1)

[2] Alexander E. Holroyd and Thomas M. Liggett. Finitely dependent coloring. *Forum of Mathematics, Pi*, 4:e9, 2016. [doi:10.1017/fmp.2016.7](https://doi.org/10.1017/fmp.2016.7) [arXiv:1403.2448v4](https://arxiv.org/abs/1403.2448v4)

[3] Siyuan Li. [A compact Markov chain with exact two-step mixing and a positive minimum jump](https://hexagonmath.org/2612.05123v1). Preprint, Hexagon 2612.05123v1, 2026.

[4] Martial Longla. Copulas, $m$-dependence, and Markov chains. *TEST*, 35(2):406–439, 2026. [doi:10.1007/s11749-026-01003-0](https://doi.org/10.1007/s11749-026-01003-0)

[5] Xin Thomson Tong and Ramon van Handel. Conditional ergodicity in infinite dimension. *Annals of Probability*, 42(6):2243–2313, 2014. [doi:10.1214/13-AOP879](https://doi.org/10.1214/13-AOP879) [arXiv:1208.3182v3](https://arxiv.org/abs/1208.3182v3)
