# Distance powers need not be locally DC in uniformly convex spaces (2015)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

We disprove the suggested uniformly convex-space case of a question of Borwein and Giladi (2015). In each of two examples a nonempty closed set is both a difference of convex sets and the zero set of a nonnegative difference of continuous convex functions. No positive power of its distance is locally a difference of finite convex functions at a common point outside the set. The first example is compact in real $\ell_p^3$ for every $1<p<2$; the second is bounded and closed in real $\ell_2$ with an equivalent uniformly convex, uniformly smooth norm that is Fréchet $C^\infty$ away from zero.

For a nonempty set $C$ in a Banach space, write $d_C(x)=\inf_{c\in C}\|x-c\|$. A DC function is a difference of two continuous finite convex functions. As in Borwein and Giladi [3, Definitions 2.2--2.3], a DC set means $A\setminus B$ with $A,B$ convex, whereas DC-representable means a sublevel set $\{f\le0\}$ of a DC function. They asked whether a common distance power has a DC decomposition locally outside such sets.

> Does there exist an exponent $\alpha>0$ for the class of uniformly convex spaces such that $d_C^\alpha$ is locally DC on $X\setminus C$ whenever $C$ is DC-representable? What if $C$ is a DC set?
>
> [Borwein and Giladi, Question 3, arXiv v1 p. 8 (2015)](https://arxiv.org/pdf/1510.04471v1#page=8), suggested class (paraphrased); also [revised author manuscript, Question 2.13, p. 9](https://carmamaths.org/resources/jon/NPDC.pdf#page=9).

The source asks more generally for classes with this property, and in fact recalls the affirmative ordinary Hilbert-space case. Our counterexamples concern the explicitly suggested uniformly convex class, not the existence of *any* affirmative class.

**Theorem 1**. *For each $1<p<2$ there is a compact nonempty set $C\subset\ell_p^3$ with $0\notin C$, both a DC set and DC-representable, for which $d_C^\alpha$ fails to be a difference of finite convex functions in any neighborhood of zero for every $\alpha>0$. There is also an equivalent uniformly convex, uniformly smooth norm on real $\ell_2$, Fréchet $C^\infty$ away from zero, admitting a bounded closed nonempty set with the same properties.*

*Proof.* Both constructions use the same obstruction on a straight line. The first exploits the exact $p$-power distance formula on a cylinder. The second separates the sharp peaks along different Hilbert coordinates so that smooth norms can be glued by a supremum without losing uniform smoothness.

### The line obstruction and the sets

Fix $1<p<2$, put $q=1/(p-1)>1$, and choose $L>0$ so that

$$
\ell_n=L(n+1)^{-q},\qquad t_n=\sum_{k\ge n}\ell_k,
 \qquad 0<t_0<1/100
$$

for $n\ge0$. Then $t_n\downarrow0$, $t_n-t_{n+1}=\ell_n$, and $\sum_n\ell_n^{p-1}$ diverges harmonically. Write $m_n=(t_n+t_{n+1})/2$ and $S=\{0,t_0,t_1,\ldots\}$. This set is compact and every point of $S$ is at least $\ell_n/2$ away from $m_n$.

Suppose a real function $F$ satisfies $F(t_n)=1$ and $F(m_n)\ge1+c\ell_n^p$ for a fixed $c>0$. If $F=f-h$ with finite convex $f,h$ on $(-r,r)$, write $L_n,R_n$ for the respective secant slopes of $h$ on $[t_{n+1},m_n]$, $[m_n,t_n]$ for sufficiently large $n$. The corresponding slopes of $F$ are at least $2c\ell_n^{p-1}$ and at most $-2c\ell_n^{p-1}$. Convexity of $f=F+h$ gives

$$
R_n-L_n\ge4c\ell_n^{p-1}.
$$

Convexity of $h$ gives $R_{n+1}\le L_n$, and hence $R_n-R_{n+1}\ge4c\ell_n^{p-1}$. All these $R_n$ are bounded below by the fixed secant slope of $h$ on $[-r/2,0]$. Telescoping contradicts divergence. Thus such an $F$ cannot be a difference of finite convex functions near zero.

For every $a>0$, the mean-value theorem gives

$$
(1+u)^a\ge 1+a\min(1,2^{a-1})u \qquad(0\le u\le1).
 \tag{1}
$$

It therefore suffices to obtain the indicated midpoint peaks for each positive power of the distance on a line through zero.

Two facts will ensure both set conditions. Let $P$ be linear into a strictly convex normed space, $\|Pc\|=1$ for every $c\in C$, and let $P$ be injective on $C$. The set of $x$ satisfying $\|Px\|\le1$ and $\|Px\|=1\Rightarrow x\in C$ is convex: equality of the image norm at an interior point of a segment of that set forces the two images to be the same unit vector, hence both endpoints are in $C$ and coincide. The set contains $A=\operatorname{conv}C$. Thus $A\setminus C$ is the part of $A$ with $\|Px\|<1$, which is convex. This makes $C=A\setminus(A\setminus C)$ a DC set.

Second, for a nonempty closed subset of a real Hilbert space, Asplund's identity [2, §5] gives

$$
d_{C,2}(x)^2=|x|^2-\sup_{c\in C}(2\langle x,c\rangle-|c|^2).
 \tag{2}
$$

The supremum is convex as a supremum of affine functions, finite and continuous by the identity and the Lipschitz continuity of distance. The difference is nonnegative and vanishes exactly on $C$. It remains a difference of continuous convex functions under a continuous linear identification with a Hilbert space. In particular this proves DC-representability for closed sets in the spaces used below, regardless of which equivalent norm defines their distances.

### A compact example

In real $\ell_p^3$ (uniformly convex and uniformly smooth by the classical $\ell_p$ results [4]), define

$$
c(s)=(s,(1-s)^{1/p},s^{1/p}),\qquad C=c(S).
$$

Continuity makes $C$ compact. Projection to its last two coordinates lies on the strictly convex $\ell_p^2$ unit sphere and is injective, so $C$ is a DC set. The Euclidean coordinate identification and (2) give DC-representability. Clearly $0\notin C$.

On the first coordinate line, with $e_0=(1,0,0)$,

$$
\|te_0-c(s)\|_p^p=1+|t-s|^p.
$$

Consequently $d_C(t_ne_0)=1$ and $d_C(m_ne_0)\ge(1+(\ell_n/2)^p)^{1/p}$. For any $\alpha>0$, (1) with $a=\alpha/p$ gives $d_C(m_ne_0)^\alpha\ge1+c_\alpha\ell_n^p$ with a fixed $c_\alpha>0$. A local convex difference for $d_C^\alpha$ near zero would restrict to a convex difference on this line, contradicting the obstruction.

### A smooth equivalent norm on Hilbert space

Let $H=\ell_2$ over the reals, $|\cdot|$ its usual norm, and $e_0,e_1,\ldots$ its orthonormal basis. We construct a family of norms with a common smooth baseline and such that at every nonzero vector their supremum is locally just one of them.

Put $\mu=103/100$. Applying Azagra's smooth maximum [1, Lemma 1, arXiv v6 p. 7] to $t$ and $\mu$, with width $2/100$, gives a convex smooth nondecreasing $1$-Lipschitz function $\phi$ with

$$
\begin{gathered}
  \max(t,\mu)\le\phi(t)\le\max(t,\mu)+1/100,\\
  \phi(t)=\mu\text{ for }t\le1.01,\qquad
  \phi(t)=t\text{ for }t\ge1.05 .
 \end{gathered}
$$

For $a,b\ge0$ define the perspective

$$
F(a,b)=\begin{cases}b\phi(a/b),& b>0,\\a,&b=0.\end{cases}
$$

Then $\max(a,\mu b)\le F(a,b)\le a+1.04b$. The plateau identities are $F(a,b)=a$ for $a\ge1.05b$ and $F(a,b)=\mu b$ for $a\le1.01b$. The function is homogeneous and subadditive on the positive quadrant: for positive second coordinates subadditivity follows from convexity of $\phi$ with weights proportional to them; adding a vector with second coordinate zero uses the $1$-Lipschitz bound in the first coordinate. It is nondecreasing in each coordinate. For the second, if $0<b_1\le b_2$, then

$$
b_1\phi(a/b_1)\le b_1\phi(a/b_2)+(b_2-b_1)a/b_2
 \le b_2\phi(a/b_2);
$$

for $b_1=0$ use $F\ge a$.

It follows that

$$
G(a,b)=\sqrt{a^2+F(|a|,|b|)^2}
$$

is an absolute norm on $\mathbb R^2$: the triangle inequality follows from subadditivity and monotonicity of $F$ and the Euclidean triangle inequality on pairs of nonnegative coordinates. It is $C^\infty$ off zero. Away from the axes this follows directly from the positive arguments of the powers and the smooth formula; near either nonzero axis the plateau identities give $\sqrt{2a^2}$ or $\sqrt{a^2+\mu^2b^2}$.

For $i\ge0$ put $\tau_i=\min(\ell_i,\ell_{\max(i-1,0)})/1000\in(0,1)$, and use the space $V=\mathbb R\oplus_p\mathbb R^2_2$. Define linear maps and seminorms

$$
\begin{aligned}
 L_ix&=\big((1-\tau_i^p)^{1/p}x_{i+1},(x_0/10,\tau_i x_{i+1})\big)\in V,\\
 M_i(x)&=\|L_ix\|_V.
 \end{aligned}
$$

The normalizations give $M_i(e_0)=1/10$ and $M_i(e_{i+1})=1$, hence $M_i(x)\le |x_0|/10+|x_{i+1}|\le1.1|x|$. Set

$$
S_i(x)=F(|x|,M_i(x)),\quad N_i(x)=\sqrt{|x|^2+S_i(x)^2},
 \quad N_*(x)=\sup_iN_i(x).
$$

Monotonicity and subadditivity make $S_i$ a seminorm and $N_i$ a norm. The bounds on $F$ give $\sqrt2|x|\le N_i(x)\le4|x|$. Thus the supremum is a finite norm equivalent to the Hilbert norm.

If $|x_{i+1}|\le0.8|x|$, then $M_i(x)\le0.9|x|$, so the first plateau gives $N_i(x)=\sqrt2|x|$. At any fixed $x\ne0$, at most one coordinate among $x_1,x_2,\ldots$ can exceed $0.75|x|$ in absolute value, because $2(0.75)^2>1$. Choose $i$ to be that possible index (or choose any $i$ if there is none). For $|y-x|<|x|/40$, every $j\ne i$ satisfies

$$
|y_{j+1}|< (0.75+1/40)|x|
 <0.8(1-1/40)|x|\le0.8|y|.
$$

All these $N_j(y)$ equal the baseline, and $N_i(y)$ is at least the baseline. Therefore

$$
N_*(y)=N_i(y) \qquad (|y-x|<|x|/40).
 \tag{3}
$$

*Uniform convexity.* The Hilbert parallelogram identity and convexity of $S_i^2$ give

$$
N_i((x+y)/2)^2\le\frac{N_i(x)^2+N_i(y)^2}{2}-\frac{|x-y|^2}{4}.
$$

If $N_*(x)=N_*(y)=1$ and $N_*(x-y)\ge\varepsilon>0$, then $|x-y|\ge\varepsilon/4$. Thus every $N_i((x+y)/2)$ is at most one, with square at most $1-\varepsilon^2/64$. Since $1-s^2\le2(1-s)$ for $0\le s\le1$, taking the supremum gives $N_*((x+y)/2)\le1-\varepsilon^2/128$. This proves uniform convexity.

*Smoothness and uniform smoothness.* At $x$ with $x_{i+1}\ne0$, the explicit expression

$$
M_i(x)^p=(1-\tau_i^p)|x_{i+1}|^p+
 ((x_0/10)^2+\tau_i^2x_{i+1}^2)^{p/2}
$$

has positive sum and smooth positive power arguments in a neighborhood. If $x\ne0$ and $x_{i+1}=0$, the first plateau makes $N_i(y)=\sqrt2|y|$ locally. Therefore $N_i$ is Fréchet $C^\infty$ away from zero; (3) gives the same for $N_*$.

For an absolute smooth scalar norm $G$ on $\mathbb R^2$ and uniformly smooth real Banach spaces $X,Y$, the absolute sum with norm $G(\|x\|,\|y\|)$ is uniformly smooth. This is the real form of the absolute-sum result in Mitani, Oshiro and Saito [5, Theorem 6.4, p. 156]. To justify the real form and arbitrary axis scalings, rescale the factor norms to normalize the scalar axes, and note that the dual sum uses the dual absolute norm $G^*$ on the two coordinate norms (by taking independent norming approximations). The dual scalar norm is strictly convex, hence uniformly convex in finite dimension. The dual factor norms are uniformly convex by uniform smoothness. Indeed, for dual unit pairs with midpoint norm tending to one, let $a_n,b_n$ be the two vectors of nonnegative coordinate norms, and $c_n$ the corresponding vector of midpoint norms. Then $G^*(a_n)=G^*(b_n)=1$, $c_n\le(a_n+b_n)/2$ coordinatewise and $G^*(c_n)\to1$. Uniform convexity forces $a_n-b_n\to0$. Along convergent scalar subsequences their common limit $a$ satisfies $G^*(a)=1$, and each limit $c\le a$ of $c_n$ equals $a$ by strict monotonicity on the positive quadrant (which follows from strict convexity and absoluteness). In each positive-limit coordinate, normalizing the dual factors and using uniform convexity forces the factor difference to zero; in zero-limit coordinates this follows by the triangle inequality. Hence the dual sum is uniformly convex, and the original sum uniformly smooth. This argument also applies to the $p$-sum of the two Hilbert factors forming $V$.

In particular the norm $U(x,z)=G(|x|,\|z\|_V)$ on $H\times V$ is uniformly smooth. Each $N_i$ is its restriction to the linear subspace $x\mapsto(x,L_ix)$, so all have a common modulus. Given $\varepsilon>0$ choose $\delta>0$ such that

$$
U(u+v)+U(u-v)-2\le\varepsilon U(v)
 \quad(U(u)=1,\ U(v)<\delta).
$$

For $N_*(x)=1$ and $N_*(y)<\min(\delta,1/200)$, we have $|x|\ge1/4$ and $|y|<|x|/40$. By (3) one and the same $i$ realizes $N_*$ at $x,x+y,x-y$, with $N_i(y)\le N_*(y)$. The common modulus gives

$$
N_*(x+y)+N_*(x-y)-2\le\varepsilon N_*(y).
$$

This is uniform smoothness, with no bound on second derivatives of the individual seminorms needed.

*The set and the peaks.* Let $K=1+\mu^2$, $R=\sqrt K$ and $N=N_*/R$. Scaling preserves all the norm properties, and equivalence ensures completeness. Put

$$
c_i=t_ie_0+e_{i+1},\qquad C=\{c_i:i\ge0\}.
$$

The set is bounded and closed (distinct points are separated by at least one in a Hilbert coordinate), and $0\notin C$. Projection onto $e_0^\perp$ maps its points injectively to the Hilbert unit sphere; the two set facts prove both DC requirements in the equivalent norm.

For $0\le t\le1/100$ put $d=t-t_i$ and $w=te_0-c_i$. We have

$$
|w|^2=1+d^2,\qquad
 M_i(w)^p=1-\tau_i^p+((d/10)^2+\tau_i^2)^{p/2}\ge1.
$$

All other indexed coordinates vanish, hence $N_*(w)=N_i(w)$. Also $|w|\le1.01M_i(w)$, so the second plateau makes

$$
N(w)^2=\frac{1+d^2+\mu^2 M_i(w)^2}{K}\ge1.
$$

Equality holds at $t=t_i$, giving $d_{C,N}(t_ie_0)=1$.

At $t=m_j$, every $i$ satisfies $|d|\ge\ell_j/2$ and $|d|\ge500\tau_i$: the closest midpoints to endpoint $t_i$ lie in its two adjacent gaps (only one if $i=0$). Thus with $A=|d|/10$ we have $\tau_i\le A/2$, and since $p>1$,

$$
M_i(w)^p\ge1+A^p-\tau_i^p\ge1+A^p/2\ge1+(\ell_j/20)^p/2.
$$

As $M_i(w)\ge1$ and $p<2$, $M_i(w)^2\ge M_i(w)^p$. The normalized squared norm is at least $1+c\ell_j^p$, where $c=\mu^2/(2K\,20^p)$ is independent of $i$. Taking the infimum over $i$ preserves this midpoint bound. By (1) with $a=\alpha/2$ every $\alpha>0$ gives the required peaks for $d_{C,N}^\alpha$. Any neighborhood of zero for $N$ contains an interval on the first coordinate line, so the line obstruction proves the second claim as well. ◻

## The ordinary Hilbert norm

The complementary positive case is classical: (2) provides a continuous convex difference globally for the squared distance to any nonempty closed set in a real Hilbert space. On the ball of radius $d_C(x)/2$ about $x\notin C$, its value stays positive. The scalar map $t\mapsto t^{\alpha/2}$ is $C^2$ on $(0,\infty)$ and locally DC there. The local scalar composition result of Veselý and Zajíček [7, Proposition 3.1] (see also [2, Theorem 2.7]) yields a continuous local DC decomposition of $d_C^\alpha$ for every $\alpha>0$. The asserted property is therefore not invariant under smooth uniformly convex equivalent renorming.

## Related work and scope

Borwein and Giladi [3, Theorem 2.3, arXiv v1 p. 8] cite the Thach--Konno representability theorem for closed sets in reflexive spaces [6]. The latter allows an extended-real lower-semicontinuous convex term; formula (2) gives the finite continuous DC representation here independently. Bačák and Borwein [2, §5, final question] earlier asked whether squared distance to all closed sets is locally DC for sufficiently nice norms. The two examples show that even uniform convexity, uniform smoothness and $C^\infty$ regularity away from zero, taken together in the second example, do not suffice. Their Example 5.1 concerns failure of the unpowered distance at points *on* a set; the obstruction here occurs at a point outside the set and simultaneously for all positive powers. No classification of all norms satisfying the positive property is asserted.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/2418761b9c458763cf58318c4b5d7df4ec05e821/results/analysis/borwein-giladi-uniformly-convex-distance-power-dc/lean) verifies the common divergent-gap obstruction, both DC-set constructions and the Hilbert squared-distance representation, the compact $\ell_p^3$ example, the smooth supremum norm construction, its uniform convexity and its uniform smoothness from a common modulus, the distance peak estimates, and the transport to the actual equivalent Banach norm and its distance. It permits arbitrary positive exponents and finite convex decompositions even without continuity in the negative statements.

Five established results are explicit theorem inputs: classical uniform convexity and uniform smoothness of the finite $\ell_p$ norm [4]; the smooth maximum [1, Lemma 1]; uniform smoothness of absolute sums and of the auxiliary $p$-sum of two Hilbert factors [5, Theorem 6.4] (real form as above); and the local scalar composition theorem [7, 2] for the positive Hilbert companion. These inputs include no distance obstruction or construction of the counterexample. Mathlib already formalizes the [uniform convexity of real inner-product spaces](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Convex.lean#L36), a classical ingredient rather than the renorming or distance obstruction. Fifteen modules were independently replayed and the twenty-three reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed both counterexamples, the revised constructions and their formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying the fifteen modules. This is not human peer review.

## Revision history

The revision replaces the quadratic testing curve by a straight line and the earlier smooth cutoff construction by locally coincident norms built with a smooth maximum. It adds verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/borwein-giladi-uniformly-convex-distance-power-dc/note.pdf) are unchanged.

## References

1. Daniel Azagra. Global and fine approximation of convex functions. *Proceedings of the London Mathematical Society*, 107:799–824, 2013. [doi:10.1112/plms/pds099](https://doi.org/10.1112/plms/pds099), [arXiv:1201.4760v6](https://arxiv.org/abs/1201.4760v6).
2. Miroslav Bačák and Jonathan M. Borwein. On difference convexity of locally Lipschitz functions. *Optimization*, 60(8–9):961–978, 2011. [doi:10.1080/02331931003770411](https://doi.org/10.1080/02331931003770411).
3. Jonathan M. Borwein and Ohad Giladi. Nearest points and delta convex functions in Banach spaces. *Bulletin of the Australian Mathematical Society*, 93(2):283–294, 2016. [doi:10.1017/S000497271500101X](https://doi.org/10.1017/S000497271500101X), [arXiv:1510.04471v1](https://arxiv.org/abs/1510.04471v1).
4. Olof Hanner. On the uniform convexity of $L^p$ and $\ell^p$. *Arkiv för Matematik*, 3:239–244, 1956. [doi:10.1007/BF02589410](https://doi.org/10.1007/BF02589410).
5. Ken-ichi Mitani, Satoru Oshiro, and Kichi-suke Saito. Smoothness of $\psi$-direct sums of Banach spaces. *Mathematical Inequalities & Applications*, 8(1):147–157, 2005. [doi:10.7153/mia-08-14](https://doi.org/10.7153/mia-08-14).
6. P. T. Thach and H. Konno. D.C. representability of closed sets in reflexive Banach spaces and applications to optimization problems. *Journal of Optimization Theory and Applications*, 91(1):1–22, 1996. [doi:10.1007/BF02192279](https://doi.org/10.1007/BF02192279).
7. Libor Veselý and Luděk Zajíček. On compositions of d.c. functions and mappings. *Journal of Convex Analysis*, 16:423–439, 2009. [doi:10.68381/jca16023](https://doi.org/10.68381/jca16023), [arXiv:0706.0624v1](https://arxiv.org/abs/0706.0624v1).
