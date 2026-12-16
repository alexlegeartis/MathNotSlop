# Stable Fraïssé homogeneity of Lebesgue spaces (2020)

**Alexey Kravatskiy** · 16 December 2026

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

We answer Problem 4.13 of Cabello Sánchez, Ferenczi and Randrianantoanina: for $1\le p<\infty$, the usual $L_p[0,1]$ is stably Fraïssé exactly when $p=2$. For $p\ne2$, we construct two embeddings of $\ell_2^k$ into $L_p[0,1]$, one isometric and the other with distortion $1+O(e^{-k/100})$, which no surjective linear isometry of $L_p[0,1]$ brings within $1/2$ in operator norm. The embeddings have nearly identical directional $p$-moments but very different distributions of directions, and $L_p$-isometries preserve these distributions after weighting by the $p$-th power of the length.

## 1. The question

Fix either real or complex scalars. A linear map $u:E\to X$ is a $\delta$-embedding if

$$
 (1+\delta)^{-1}\|x\|\ \leq\ \|u x\|\ \leq\ (1+\delta)\|x\|
 \qquad (x\in E).
$$

Stable Fraïssé means that for every $\varepsilon>0$, there is $\delta>0$ such that for **every finite-dimensional** subspace $E\subset X$ and **every pair** of $\delta$-embeddings $u,v:E\to X$, one can find a surjective linear isometry $g:X\to X$ with $\|g u-v\|\leq\varepsilon$. Crucially the same $\delta$ must work across all dimensions.

Cabello Sánchez, Ferenczi and Randrianantoanina asked about stable Fraïssé homogeneity of the usual $L_p$ spaces [1, Problem 4.13]; Ferenczi repeated the question for non-even $p$ in 2024 [2, slide 21]. The ordinary, dimension-dependent Fraïssé property is already known for $1\le p<\infty$ with $p\notin\{4,6,8,\ldots\}$ [3, Theorem 4.1]. For $p\in\{4,6,8,\ldots\}$, approximate ultrahomogeneity already fails [3, Proposition 2.10]. The construction below covers those exponents as well.

**Theorem.** $L_p[0,1]$ is stably Fraïssé if and only if $p=2$, for $1\leq p<\infty$. More precisely, for each fixed $p\ne2$ and all sufficiently large integers $k$, there are maps $u_k,v_k:\ell_2^k\to L_p[0,1]$, $u_k$ isometric and $v_k$ an $e^{-k/100}$-embedding, with

$$
 \inf_{g\in\operatorname{Isom}(L_p[0,1])}\|g u_k-v_k\|>\tfrac12.
$$

To use a literal subspace of $L_p[0,1]$ as domain, take $E=u_k(\ell_2^k)$ and replace $u_k$ by inclusion and $v_k$ by $v_k u_k^{-1}$. Thus the uniform modulus at $\varepsilon=\tfrac12$ does not just fail to be independent of dimension: it is at most $e^{-k/100}$ in all sufficiently large dimensions.

For $p=2$, given two $\delta$-embeddings in a Hilbert space, their polar decompositions $u=U_1 P_1,v=U_2P_2$ have isometric parts and $\|P_i-I\|\leq \delta$, since the singular values lie between $(1+\delta)^{-1}$ and $1+\delta$. A full orthogonal/unitary isometry extending $U_2 U_1^{-1}$ on their ranges gives error $\|P_1-P_2\|\leq2\delta$. This proves the positive direction.

## 2. Uniform spherical rows and finite empirical rows

Let $S=S(\mathbb K^k)$ be the Euclidean unit sphere with Haar-uniform probability $\sigma$, and let

$$
 m=m_{k,p}=\int_S |\langle a,u\rangle|^p\,d\sigma(u)\quad(\|a\|_2=1),\qquad c=m^{-1/p}.
$$

In the complex field take the scalar product linear in $a$; this makes the resulting embeddings linear. Invariance makes $m$ independent of $a$. There is $b_p>0$ with $m\geq b_p k^{-p/2}$ in either field. For an elementary check, on the real unit sphere in dimension $d$, one real coordinate $Z$ satisfies $\mathbb E Z^2=1/d$ and $\mathbb E Z^4=3/[d(d+2)]$. These follow by Gaussian polar decomposition or coordinate symmetry and rotation in the first two coordinates. The Cauchy–Schwarz/Paley–Zygmund inequality gives $\Pr(|Z|\geq(2d)^{-1/2})\geq1/12$. Take $d=k$ in the real case and $d=2k$ in the complex case, using $|u_1|\geq|\Re u_1|$.

Realize a uniform sphere-valued measurable function $U_0$ on the Lebesgue probability space (e.g. map to $d$ independent standard Gaussians and normalize). Define

$$
 u_k(a)(t)=\langle a,c\,U_0(t)\rangle .
$$

By normalization, $u_k$ is isometric.

Given $0<\eta<1/2$, take $N$ independently uniform points $u_i\in S$. For a fixed $a\in S$, the summands $|\langle a,u_i\rangle|^p$ lie in $[0,1]$ and have mean $m$. Hoeffding’s inequality [4, Theorem 2] gives failure probability at most $2\exp(-N\eta^2m^2/2)$ for empirical error larger than $\eta m/2$. An $r$-net of $S$ for $r=\eta m/(4p)$ can be taken of size at most $(1+2/r)^d$, $d=\dim_{\mathbb R}\mathbb K^k$ (packing disjoint radius-$r/2$ balls). The empirical function is $p$-Lipschitz on $S$, since $t\mapsto t^p$ is $p$-Lipschitz on $[0,1]$, and the expectation is constant. With

$$
 N=\left\lceil \frac{2}{\eta^2m^2}
 \left[1+\log 2+d\log\left(1+\frac{8p}{\eta m}\right)\right]\right\rceil
$$

the union-bound failure probability on the net is at most $e^{-1}$. Off the net the extra error is at most $\eta m/4$. Hence one deterministic realization satisfies

$$
 1-\eta\ \leq\ (Nm)^{-1}\sum_{i=1}^N|\langle a,u_i\rangle|^p
 \ \leq\ 1+\eta\qquad(a\in S).
$$

On $N$ equal intervals in $[0,1]$, take $v_k(a)$ to have row vector $c u_i$ on interval $i$. The last display gives $ (1-\eta)^{1/p}\|a\|_2\leq\|v_k(a)\|_p\leq(1+\eta)^{1/p}\|a\|_2$. For any $0<\delta\leq 1$ it suffices to take $\eta=\delta/4$: $(1-\eta)^{1/p}\geq1-\eta\geq(1+\delta)^{-1}$ and $(1+\eta)^{1/p}\leq1+\eta\leq1+\delta$. The moment bound shows $N=O_p(\eta^{-2} k^{p+1}(1+\log(k/\eta)))$. In particular, for $\delta=e^{-k/100}$ this is $O_p(e^{k/50}k^{p+2})$.

## 3. Caps and the weighted direction law

For a fixed $w\in S$, the cap $\{u:|\langle u,w\rangle|>1/2\}$ has probability at most $2(7/6)^{-(k-1)/2}$ in either field. To check directly, rotate $w$ to the first field coordinate and use a real Gaussian vector $G\in\mathbb R^d$ normalized by its Euclidean length. Write $R$ for the sum of squares of the first field coordinate ($l=1$ real square over $\mathbb R$, $l=2$ real squares over $\mathbb C$), and $S'$ for the other $d-l$ squares. The event implies $3R>S'$. Apply Markov to $\exp((3R-S')/12)$: its expectation is $2^{l/2}(7/6)^{-(d-l)/2}$, using the chi-square moment-generating function. This implies the stated common bound. Thus

$$
 \alpha=\sigma\{u:\max_i|\langle u,u_i\rangle|>1/2\}
 \leq 2N(7/6)^{-(k-1)/2}=o(1)
$$

also for $N=O_p(e^{k/50}k^{p+2})$, since $\frac12\log(7/6)>1/50$.

**Lemma (weighted direction law).** Let $p\ne2$ and let $T:L_p[0,1]\to L_p(\nu)$ be a linear isometric embedding, not necessarily surjective. Put $h=T1$. For any finite tuple $f=(f_1,\ldots,f_k)$, the joint law of $((Tf_1)/h,\ldots,(Tf_k)/h)$ under the probability measure $|h|^p\,d\nu$ equals the joint law of $f$ under Lebesgue measure. The values of the quotients on $\{h=0\}$ are immaterial, and each $Tf_j$ vanishes there almost everywhere.

**Proof.** We use the disjointness argument in Lamperti [5, Theorem 3.1]. For scalars $a,b$, consider

$$
 |a+b|^p+|a-b|^p-2|a|^p-2|b|^p .
$$

This quantity is zero if either scalar is zero. Otherwise it is strictly positive for $p>2$ and strictly negative for $p<2$. Indeed, use $|a+b|^2+|a-b|^2=2(|a|^2+|b|^2)$, convexity or concavity of $t^{p/2}$, and strict superadditivity or subadditivity on positive arguments. The sign is the same at every point. Consequently equality of the corresponding integrated powers detects disjointness, which $T$ therefore preserves.

For a finite measurable partition $(D_i)$, the functions $T1_{D_i}$ are disjoint and sum to $h$. Let $B_i$ be the support of $T1_{D_i}$. Then $T1_{D_i}=h1_{B_i}$ almost everywhere and $\int_{B_i}|h|^p\,d\nu=|D_i|$. This gives the joint law for simple tuples. By density, every $Tf_j$ is supported on $\{h\ne0\}$ up to null sets. Dividing by $h$ preserves the $L_p$ approximation error when the target is equipped with $|h|^p\,d\nu$. Approximation and convergence in probability give the joint law for every finite tuple. $\square$

## 4. Operator-norm separation

Let $A(t),B(t)$ be the rows of $gu_k,v_k$, so $gu_k(a)(t)=\langle a,A(t)\rangle$ and $v_k(a)(t)=\langle a,B(t)\rangle$. By the lemma, $A=c\overline h z'$ in the complex case and $A=chz'$ in the real case, where $h=g1$ and $z'$ is uniform under $|h|^p\,dt$. Hence the projective direction of $A$, weighted by $\|A(t)\|_2^p/c^p$, has the projectivized spherical law. Outside the cap union for the projective direction of $A(t)$, the distance of $A(t)$ to each one-dimensional field line $\mathbb K u_i$ is at least $(\sqrt3/2)\|A(t)\|_2$, by orthogonal projection. In particular $\|A-B\|_2\geq(\sqrt3/2)\|A\|_2$ there, regardless of the weight of the isometry. The same inequality is automatic if $A=0$. Integrating and using the weighted angular invariant,

$$
 \int\|A(t)-B(t)\|_2^p\,dt\ \geq\
 (\sqrt3/2)^p c^p(1-\alpha).
$$

Averaging over the unit sphere in the domain, Fubini and rotational invariance yield

$$
 \begin{aligned}
 \|g u_k-v_k\|^p
 &\geq \int_S\|(g u_k-v_k)(a)\|_{L_p}^p\,d\sigma(a)\\
 &= m\int\|A(t)-B(t)\|_2^p\,dt\\
 &\geq(\sqrt3/2)^p(1-\alpha).
 \end{aligned}
$$

The cancellation $mc^p=1$ is exact. For all sufficiently large $k$ this exceeds $2^{-p}$, independently of $g$, proving the theorem.

**Ambient reformulation.** The negative estimate also holds after any two linear isometric embeddings of the two copies of $L_p[0,1]$ into a common standard $L_p$ space. The first embedding preserves the weighted angular law by the lemma; the second row remains on the same finite collection of lines or is zero. This concerns embeddings of the whole ambient spaces.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check the references, and prepare the manuscript.

## References

1. F. Cabello Sánchez, V. Ferenczi and B. Randrianantoanina, [*On Mazur rotations problem and its multidimensional versions*](https://www.ime.usp.br/~ferenczi/cfr.pdf#page=37), São Paulo J. Math. Sci. **16** (2022), 406–458, Problem 4.13, p. 442; [first preprint, 2020](https://arxiv.org/pdf/2012.08344v1#page=38).
2. V. Ferenczi, [*On Mazur rotations problem and its topological and multidimensional aspects, Part 3*](https://banach24.unizar.es/talks/ferenczi3.pdf#page=21), CIEM Castro Urdiales, 2024, slide 21.
3. V. Ferenczi, J. López-Abad, B. Mbombo and S. Todorčević, [*Amalgamation and Ramsey properties of $L_p$ spaces*](https://doi.org/10.1016/j.aim.2020.107190), Adv. Math. **369** (2020), 107190.
4. W. Hoeffding, [*Probability inequalities for sums of bounded random variables*](https://doi.org/10.1080/01621459.1963.10500830), J. Amer. Statist. Assoc. **58** (1963), 13–30.
5. J. Lamperti, [*On the isometries of certain function-spaces*](https://msp.org/pjm/1958/8-3/pjm-v8-n3-p09-s.pdf#page=4), Pacific J. Math. **8** (1958), 459–466.
