# A bi-Lipschitz rigid quasi-surface (2024)

Alexey Kravatskiy

Research led by OpenAI Dot

31 December 2026

## Abstract

There is a metric on the unit square that is quasisymmetrically equivalent to the Euclidean metric but whose only bi-Lipschitz self-homeomorphism is the identity. The same holds for the open square. This answers a question of Sheng, Wei and Wen. More generally, alternating scale blocks in the construction allow two independent local dimension functions to be prescribed, one for Hausdorff dimension and one for upper box dimension.

## Original question

A quasi-surface, in the terminology of Sheng, Wei and Wen [1], is a metric space quasisymmetrically equivalent to an open or closed planar Jordan domain. Write $BL(X)$ and $ISO(X)$ for the groups of bi-Lipschitz self-homeomorphisms and isometries, respectively. Their Introduction concludes with the question:

> To our knowledge, the question of constructing a quasi-surface $X$ such that $BL(X)=ISO(X)$ is open.

Source: [Sheng, Wei and Wen, *Topology and its Applications* 353 (2024), article 108960, Introduction (last paragraph)](https://doi.org/10.1016/j.topol.2024.108960).

We construct a quasi-surface for which both groups are trivial. The question is separate from the authors' main theorem about rigid carpets with rectifiable peripheral circles.

## A metric with two local dimension functions

Let $Q=[0,1]^2$. The notation $|x-y|$ will mean the maximum norm, which is bi-Lipschitz equivalent to the Euclidean norm. For a metric $d$ inducing the usual topology on $Q$, let

$$
H(x)=\inf_{U\ni x}\dim_H(U,d),\qquad
B(x)=\inf_{U\ni x}\overline{\dim}_B(U,d),
$$

where the infima range over relative open neighborhoods. Here $\dim_H$ is Hausdorff dimension and $\overline{\dim}_B$ is upper box dimension, computed from the least number $N_\delta(U)$ of sets of diameter at most $\delta$ covering $U$ by

$$
\overline{\dim}_B(U,d)
=\limsup_{\delta\downarrow0}\frac{\log N_\delta(U)}{\log(1/\delta)}.
$$

Both functions are invariant under bi-Lipschitz homeomorphisms, since these maps preserve both dimensions and take relative open neighborhoods to relative open neighborhoods.

**Theorem.** Let $a,b:Q\to\mathbb R$ be Lipschitz functions with

$$
0<\alpha\le a(x)\le b(x)\le\beta<1
\qquad (x\in Q)
$$

for fixed $\alpha,\beta$. There exists a metric $d$ on $Q$ such that the identity from the Euclidean square to $(Q,d)$ is quasisymmetric and

$$
H(x)=\frac{2}{b(x)},\qquad B(x)=\frac{2}{a(x)}
\qquad (x\in Q).
$$

The same formulas hold on the open square with its restricted metric and relative neighborhoods.

Choose the integer block endpoints $N_0=0$ and $N_k=2^{k^2}$ for $k\ge1$. For $N_{k-1}<n\le N_k$, put $c_n=a$ if $k$ is odd and $c_n=b$ if $k$ is even. Define

$$
A_0(x)=0,\qquad A_n(x)=\sum_{j=1}^n c_j(x),\qquad L_n(x)=2^{-A_n(x)}.
$$

If $n\ge m\ge0$, then

$$
2^{-\beta(n-m)}\le \frac{L_n(x)}{L_m(x)}
\le 2^{-\alpha(n-m)}. \tag{1}
$$

Let $K$ be a common Lipschitz constant for $a,b$; then $A_n$ is $nK$-Lipschitz. Since $N_{k-1}/N_k\to0$, uniformly on $Q$ we have

$$
\frac{A_{N_{2k-1}}}{N_{2k-1}}\to a,\qquad
\frac{A_{N_{2k}}}{N_{2k}}\to b. \tag{2}
$$

Indeed, the error at the end of block $k$ is at most $(\beta-\alpha)N_{k-1}/N_k$.

For $i=1,2$ and $n\ge0$ define

$$
F_{n,i}(x)=L_n(x)
\bigl(\cos(2\pi 2^n x_i),\sin(2\pi 2^n x_i)\bigr).
$$

With the Euclidean norm $\|\cdot\|_2$ on the range of these maps, put

$$
d(x,y)=\max\left\{|x-y|,\ \sup_{n\ge0,\ i=1,2}
\|F_{n,i}(x)-F_{n,i}(y)\|_2\right\}. \tag{3}
$$

This is a finite metric: the component pseudometrics are uniformly bounded, and the first term separates points.

## Distance estimates and quasisymmetry

For $x\ne y$, let $r=|x-y|$ and $m=\lfloor\log_2(1/r)\rfloor$, so $2^{-m-1}<r\le2^{-m}$. We claim that there are constants $c,C>0$, independent of $x,y$, with

$$
cL_m(x)\le d(x,y)\le CL_m(x). \tag{4}
$$

For the lower bound, if $m\ge1$, take a coordinate $i$ attaining $r$ and the frequency $n=m-1$. The phase difference lies in $(\pi/2,\pi]$. Thus the corresponding unit vectors $u,v$ satisfy $u\cdot v\le0$, and

$$
\|L_n(x)u-L_n(y)v\|_2^2
\ge L_n(x)^2\ge L_m(x)^2.
$$

For $m=0$, $d(x,y)\ge r>1/2=L_0(x)/2$.

For the upper bound, when $0\le n\le m$, we have

$$
|A_n(x)-A_n(y)|\le Knr\le K,\qquad
|L_n(x)-L_n(y)|\le C_0 L_n(x)nr
$$

for a constant $C_0$ depending only on $K$. The second inequality follows from the mean value theorem applied to $2^u$ on $[-K,K]$. The chord of a unit circle is at most its absolute phase difference, so a constant $C_1$ satisfies

$$
\begin{aligned}
\|F_{n,i}(x)-F_{n,i}(y)\|_2
&\le C_1 L_n(x)2^n r\\
&\le C_1 L_m(x)2^{-(1-\beta)(m-n)},
\end{aligned}
$$

using (1) and $r\le2^{-m}$. When $n>m$, the comparison at $m$ and (1) instead give

$$
\|F_{n,i}(x)-F_{n,i}(y)\|_2
\le (1+2^K)L_m(x)2^{-\alpha(n-m)}.
$$

Finally, $r\le2^{-m}\le L_m(x)$. Taking the supremum yields (4).

In particular, $d$ is bounded below by a constant times $r^\beta$ and above by a constant times $r^\alpha$, so induces the usual topology. For distinct $x,y,z$, set $t=|x-y|/|x-z|$, and let $m_y,m_z$ be the corresponding scale indices. If $t\le1$, then $m_y\ge m_z$ and by (4) and (1),

$$
\frac{d(x,y)}{d(x,z)}
\le \frac{C}{c}\,2^{-\alpha(m_y-m_z)}
\le \frac{C}{c}\,2^\alpha t^\alpha.
$$

Here $2^{m_z-m_y}<2t$. If $t\ge1$, then $m_y\le m_z$ and similarly the ratio is at most $(C/c)2^\beta t^\beta$. The increasing homeomorphism $\eta(t)=D\max(t^\alpha,t^\beta)$ of $[0,\infty)$, with $D$ sufficiently large, is therefore a quasisymmetry control function. Passing from the maximum norm to the Euclidean norm only changes the control function.

## Computing the local dimensions

Fix $x\in Q$ and take $\varepsilon>0$ small enough that $a(x)-\varepsilon>0$ and $b(x)+\varepsilon<1$. Choose a relative open ball $U$ about $x$ small enough that each of $a,b$ varies from its value at $x$ by less than $\varepsilon$ on $U$. Even at a boundary point of $Q$, $U$ contains a nonempty Euclidean open rectangle, so has Euclidean Hausdorff and upper box dimensions equal to two. The argument below also applies to relative neighborhoods of interior points in the open square.

For $y,z\in U$, (4) and the bounds on $c_j(y)$ give

$$
c |y-z|^{b(x)+\varepsilon}\le d(y,z)
\le C_2 |y-z|^{a(x)-\varepsilon}. \tag{5}
$$

A Hölder bound $d_2\le M d_1^\gamma$ changes cover diameters by at most $M$ times their $\gamma$-th power, and hence multiplies the Hausdorff or upper box dimension by at most $1/\gamma$. Applying this observation to the inverse and then the forward identity in (5) gives

$$
\dim_H(U,d)\ge \frac2{b(x)+\varepsilon},\qquad
\overline{\dim}_B(U,d)\le \frac2{a(x)-\varepsilon}.
$$

The opposite inequalities use different scales. First let $M=N_{2k}\to\infty$. By (2), for some $e_M\to0$ we have $A_M(y)\ge M(b(x)-\varepsilon-e_M)$ for every $y\in U$. Cover $U$ by intersections with the dyadic squares of side $2^{-M}$ in $Q$. There are at most $4\cdot2^{2M}$ such sets. Within one square, a pair of distinct points has scale index at least $M$, so (4) and monotonicity of $L_n$ bound its $d$-diameter by

$$
C2^{-M(b(x)-\varepsilon-e_M)}.
$$

For $s>2/(b(x)-\varepsilon)$, the sum of the $s$-th powers of these diameters is bounded by

$$
4C^s2^{2M-Ms(b(x)-\varepsilon-e_M)}\longrightarrow0.
$$

It follows from the definition of Hausdorff measure that $\dim_H(U,d)\le2/(b(x)-\varepsilon)$.

For the upper box lower bound, let $M=N_{2k-1}\to\infty$. This time $A_M(y)\le M(a(x)+\varepsilon+e_M)$ uniformly on $U$ for some $e_M\to0$. Place a square grid with spacing $2^{-M}$ in a fixed Euclidean open rectangle contained in $U$. There are at least $c_U2^{2M}$ grid points, for a constant $c_U>0$ and sufficiently large $M$. Any distinct pair has scale index at most $M$, so its $d$-distance is at least

$$
c2^{-M(a(x)+\varepsilon+e_M)}.
$$

Writing $\delta_M$ for one half of this lower bound, we obtain

$$
N_{\delta_M}(U)\ge c_U2^{2M},
\qquad
\overline{\dim}_B(U,d)\ge\frac2{a(x)+\varepsilon}.
$$

Thus $\dim_H(U,d)$ lies between $2/(b(x)+\varepsilon)$ and $2/(b(x)-\varepsilon)$, and $\overline{\dim}_B(U,d)$ lies between $2/(a(x)+\varepsilon)$ and $2/(a(x)-\varepsilon)$. Taking the infima along a neighborhood base as $\varepsilon\downarrow0$ proves the two identities in the theorem. Restriction preserves all estimates, proving the open-square assertion as well.

## Rigidity

Apply the theorem with

$$
a(x)=\frac14+\frac{x_1}{16},\qquad
b(x)=\frac34+\frac{x_2}{16}.
$$

These satisfy its hypotheses with $\alpha=1/4$ and $\beta=13/16$. The pair $(H(x),B(x))$ uniquely specifies both coordinates of $x$. Every bi-Lipschitz self-homeomorphism preserves the pair, hence fixes every point. Consequently $BL(Q,d)=ISO(Q,d)=\{\mathrm{id}\}$, and the same is true of the open square. This answers the question.

The construction answers precisely the bi-Lipschitz question, not quasisymmetric rigidity. Conjugation of the Euclidean square's quasisymmetries by the parametrization gives nontrivial quasisymmetries here. Nor does the proof assert rectifiability, a length metric or planar realizability with the Euclidean ambient distance.

## Related Work

Romney [2] constructs quasisymmetric metric models of cubes with failure of absolute continuity for the inverse parametrization. His method is an antecedent of Sheng, Wei and Wen's own metric construction [1]. The rigidity results of Bonk and Merenkov [3, 4] concern standard square Sierpiński carpets, whereas our space is homeomorphic to a disk. Local Hausdorff dimension on quasilines was studied by Huo and Wu [5], and local fractal dimensions of graphs of continuous functions by Yu and Feng [6, Definition 3.3 and Remark 3.4]. The local dimensions used here are intrinsic dimensions of neighborhoods, not new definitions of these invariants.

Recent work of Wen [7] treats periodic quasiconformal extensions and rigidity of quasi-round or square carpets, including fixation of specified peripheral circles or vertices. Wang and Wen [8, §1, equation (9)] study quasisymmetries and bi-Lipschitz groups of self-similar carpets. Wei, Rao, Wang and Wen [9] study rigidity of square carpets in rectangle rings with prescribed fixed vertices. These concern a different topological class from quasi-surfaces. Our contribution is the simultaneous realization of the two independent intrinsic growth profiles by metric (3), rather than a rigidity theorem for carpets or an originality claim about snowflaking or the ordinary notion of local dimension.

## AI Usage

OpenAI Dot developed the alternating-scale metric construction and the proof, and examined the original problem and related literature.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the complete proof and the related literature.

## References

1. Y. Sheng, C. Wei and F. Wen. [Note on quasisymmetric rigidity of carpets](https://doi.org/10.1016/j.topol.2024.108960). *Topology and its Applications* **353** (2024), 108960.
2. M. Romney. [Singular quasisymmetric mappings in dimensions two and greater](https://doi.org/10.1016/j.aim.2019.05.022). *Advances in Mathematics* **351** (2019), 479–494. [arXiv:1803.02322v2](https://arxiv.org/abs/1803.02322v2).
3. M. Bonk and S. Merenkov. [Quasisymmetric rigidity of square Sierpiński carpets](https://doi.org/10.4007/annals.2013.177.2.5). *Annals of Mathematics* **177** (2013), 591–643. [arXiv:1102.3224](https://arxiv.org/abs/1102.3224).
4. M. Bonk and S. Merenkov. [Square Sierpiński carpets and Lattès maps](https://doi.org/10.1007/s00209-019-02435-1). *Mathematische Zeitschrift* **296** (2020), 695–718. [arXiv:1801.09320](https://arxiv.org/abs/1801.09320).
5. S. J. Huo and S. J. Wu. [Hausdorff dimensions of quasilines and differentiability of quasisymmetric homeomorphisms](https://doi.org/10.1007/s10114-016-4713-2). *Acta Mathematica Sinica, English Series* **32** (2016), 499–506.
6. B. Yu and J. Feng. [A note on local fractal dimensions of graphs of continuous functions](https://doi.org/10.3934/dcdss.2025101). *Discrete and Continuous Dynamical Systems – S* **25** (2026), 260–278.
7. F. Wen. [Periodic Beurling–Ahlfors Extensions and Quasisymmetric Rigidity of Carpets](https://arxiv.org/abs/2512.24649v1). arXiv:2512.24649v1 (2025).
8. X.-H. Wang and F. Wen. [Quasisymmetry of self-similar carpets](https://arxiv.org/abs/2611.13725). arXiv:2611.13725 (2026).
9. C. Wei, F. Rao, X. Wang and S. Wen. [On quasiconformal geometry of quasi-round carpets](https://doi.org/10.1360/SSM-2025-0034). *Scientia Sinica Mathematica* **56** (2026), 1697.
