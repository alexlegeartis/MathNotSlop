# Which $Z$-entropies are Lesche stable? Tempesta's 2016 question

Note 890 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027.

## Abstract

We prove necessary and sufficient conditions for the dimension-uniform Lesche stability of Tempesta's $Z$-entropies (2016). Below order one, stability is equivalent to a positive dilation growth condition on the group logarithm at infinity and implies a power modulus. Above order one, it is equivalent to finiteness of the logarithm's lower endpoint. In every unstable case the normalized modulus equals one at all positive distances. The same classification holds for spectral $Z$-entropies of density matrices.

In Definitions 4.1 and 6.2 of his 2016 paper, Tempesta [8] associates a $Z$-entropy to a continuous, strictly increasing, strictly concave group logarithm $L:(0,\infty)\to\mathbb R$, normalized by $L(1)=0$, and a real order $\alpha>0$, $\alpha\ne1$. On a probability vector $p=(p_i)_{i=1}^W$, it is
$$
 P(p)=\sum_i p_i^\alpha,\qquad Z(p)=\frac{L(P(p))}{1-\alpha}.
$$
In Section 11, Tempesta asks:

> An open problem is to establish whether the $Z$-entropies are Lesche stable.
>
> [Tempesta, Section 11, p. 15 (2016)](https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.2016.0143#page=15)

He conjectures behavior like Rényi entropy. We give criteria directly in terms of $L$, without an analyticity restriction.

Write $u_W=(1/W,\ldots,1/W)$, and let $t(p,q)=\frac12\sum_i|p_i-q_i|$ be total variation. Jensen's inequality and $0\le p_i\le1$ give
$$
 1\le P(p)\le W^{1-\alpha}\quad(0<\alpha<1),\qquad
 W^{1-\alpha}\le P(p)\le1\quad(\alpha>1).
$$
For $W\ge2$, $Z(u_W)>0$ is the maximum; a point mass has entropy zero. Set
$$
 \Omega(t)=\sup_{\substack{W\ge2,\ p,q\\t(p,q)\le t}}
 \frac{|Z(p)-Z(q)|}{Z(u_W)}
 =\sup_{\substack{W\ge2,\ p,q\\t(p,q)\le t}}
 \frac{|L(P(p))-L(P(q))|}{|L(W^{1-\alpha})|}.
$$
It lies between zero and one; Lesche stability is precisely $\lim_{t\downarrow0}\Omega(t)=0$.

**Theorem 1.** For $0<\alpha<1$, put $h(x)=L(1+x)$, $x\ge0$. Stability is equivalent to each of
$$
 \exists A>1:\ \liminf_{x\to\infty}\frac{h(Ax)}{h(x)}>1,
 \qquad
 \liminf_{x\to\infty}\frac{xh'_+(x)}{h(x)}>0.
$$
When stable, $\Omega(t)\le C t^b$ for some $C,b>0$ and $0\le t\le1$. For $\alpha>1$, stability is equivalent to $L(0+)>-\infty$. In either regime failure implies $\Omega(t)=1$ at every $0<t\le1$.

**Proof.**

The largest power sum diverges below order one and the smallest tends to zero above order one as dimension increases. A ratio under dilation of $h$ governs the first regime; an ordinary compact-interval continuity modulus suffices in the second precisely when the lower endpoint is finite.

### Below order one: comparison of moduli

The function $h$ is increasing and concave, with $h(0)=0$ and $h(x)>0$ for $x>0$. Concavity gives
$$
 h(sx)\ge s h(x)\quad(0\le s\le1),
 \qquad h(Ax)\le A h(x)\quad(A\ge1).
\tag{1}
$$
When $v+w>0$, applying the first inequality with $s=v/(v+w)$ and $s=w/(v+w)$ gives $h(v+w)\le h(v)+h(w)$. It follows that
$$
 |h(v)-h(w)|\le h(|v-w|)\quad(v,w\ge0).
\tag{2}
$$
For $a,b\ge0$, $ (a+b)^\alpha\le a^\alpha+b^\alpha$. For probability vectors let $g_i=(p_i-q_i)_+$. Then $p_i\le q_i+g_i$ and $\sum_i g_i=t(p,q)$, since the signed differences sum to zero. By subadditivity of the power and Jensen,
$$
 P(p)-P(q)\le\sum_i g_i^\alpha\le W^{1-\alpha}t(p,q)^\alpha.
$$
Interchanging $p,q$ bounds the absolute difference.

Put $x_W=W^{1-\alpha}-1>0$ and $K=2+1/x_2$. Since $x_W\ge x_2$, $1+x_W\le Kx_W$. By (1)–(2), when the distance is at most $t$, the normalized entropy difference is at most
$$
 \frac{h((1+x_W)t^\alpha)}{h(x_W)}
 \le K\frac{h(t^\alpha x_W)}{h(x_W)}.
\tag{3}
$$
Define the full dilation modulus
$$
 R(s)=\sup_{x>0}\frac{h(sx)}{h(x)},\qquad 0\le s\le1.
$$
By (1) and monotonicity $s\le R(s)\le1$. Equation (3) gives $\Omega(t)\le K R(t^\alpha)$.

For the reverse comparison use the point mass and the vector
$$
 q=(1-t,t/(W-1),\ldots,t/(W-1)).
$$
Their distance is exactly $t$. Set $\delta_\alpha=(1/2)^{1/(1-\alpha)}$. For $0<t\le\delta_\alpha$ we have $t\le t^\alpha/2$. Also
$(W-1)^{1-\alpha}\ge x_W$, by subadditivity of positive powers of order $1-\alpha$, and $(W-1)^{1-\alpha}\ge1$. Hence
$$
 P(q)-1\ge t^\alpha(W-1)^{1-\alpha}-t
 \ge \tfrac12 t^\alpha x_W .
$$
Equations (1) and monotonicity show
$$
 \frac{h(t^\alpha x_W)}{h(x_W)}\le2\Omega(t).
\tag{4}
$$

The grid $x_W$ controls the continuous ratio up to a constant. For $x\ge x_2$, take
$$
 W=\left\lceil(1+x)^{1/(1-\alpha)}\right\rceil .
$$
Then $W\ge2$, $x\le x_W\le Kx$: the unrounded inverse-power coordinate is at least two, its ceiling is at most twice that value, and $2^{1-\alpha}\le2$. For $0<s\le1$ this gives
$$
 \frac{h(sx)}{h(x)}\le K\frac{h(sx_W)}{h(x_W)}.
\tag{5}
$$
For small $x$, concavity of $L$ on the positive reals supplies a useful upper linear bound valid for all $x\ge0$. The secant slope from $1$ to $1+x$ does not exceed the slope from $1/2$ to $1$, so $h(x)\le C_0x$ with $C_0=-2L(1/2)>0$. On $0<x\le x_2$, concavity of $h$ also gives $h(x)\ge xh(x_2)/x_2$. Thus the ratio $h(sx)/h(x)$ is at most $C_0x_2s/h(x_2)$; by (1), $s\le h(sx_2)/h(x_2)$. Combining this with (4)–(5), we obtain for $0<t\le\delta_\alpha$,
$$
 B^{-1} R(t^\alpha)\le\Omega(t)\le K R(t^\alpha),
 \qquad
 B=\max\{2K,\,2C_0 x_2/h(x_2)\}>0 .
\tag{6}
$$

### Below order one: growth, stability and maximal instability

Suppose $h(Ax)\ge r h(x)$ for some $A,r>1$ and every $x\ge M>0$. This bound can be made global by reducing $r$. Indeed set $Z_0=2+AM$, $D=L(Z_0)-L(1+AM)>0$. For $0<x\le M$, the secant slope on $[1+x,1+Ax]$ is at least that on $[1+Ax,Z_0]$, which is at least $D/Z_0$. Therefore
$$
 h(Ax)-h(x)\ge (A-1)xD/Z_0
 \ge \frac{(A-1)D}{Z_0 C_0}\,h(x).
$$
Together with the original tail bound this gives $h(Ax)\ge r' h(x)$ for all $x>0$, with $r'>1$. Relabel $r'$ as $r$.

If $b_0=\log r/\log A>0$, iterating this inequality gives $h(A^{-j}x)\le r^{-j}h(x)$. Choose $j$ with $A^{-j-1}<s\le A^{-j}$; then $A^{-j}\le As$, so
$$
 R(s)\le r\,s^{b_0}.
\tag{7}
$$
By (3), $\Omega(t)\le Kr\,t^{\alpha b_0}$ on $0\le t\le1$; the bound at zero follows from equality of probabilities. This proves stability under the first condition.

To compare the two growth tests, use the standard one-sided derivatives of a concave function. At any positive $x<y$, $h'_+(y)\le (h(y)-h(x))/(y-x)\le h'_+(x)$. If $h(Ax)\ge rh(x)$ on a tail, the upper secant bound gives $x h'_+(x)\ge(r-1)h(x)/(A-1)$ there. Conversely, if $x h'_+(x)\ge c h(x)$ on a tail for $c>0$, the lower secant bound at $2x$ gives
$$
 h(2x)-h(x)\ge xh'_+(2x)\ge \tfrac c2 h(2x)\ge\tfrac c2 h(x).
$$
This is the first condition with $A=2$. The two tail inequalities are exactly the stated strict liminf conditions.

Finally, suppose the first condition fails. Fix $0<t\le1$, set $\tau=\min\{t,\delta_\alpha\}>0$, $s=\tau^\alpha>0$, and choose $A\ge\max\{2,2K/s\}$. For every $r>1$, failure gives an $x\ge x_2$ with $h(Ax)<r h(x)$. Take a grid point bracketing $2x/s$ as above. Then $s x_W/2\ge x$ and $x_W\le A x$. The spike at distance $\tau\le t$ used in (4) has normalized entropy at least
$$
 \frac{h(sx_W/2)}{h(x_W)}\ge\frac{h(x)}{h(Ax)}>\frac1r.
$$
As $r\downarrow1$, this proves $\Omega(t)=1$. In particular stability fails. This proves the low-order equivalences and estimates.

### Above order one: a compact-interval modulus

For $\alpha>1$, let $N(p)=P(p)^{1/\alpha}$ be the usual $\ell^\alpha$ norm. The positive coordinate gain argument used before, now with Minkowski's inequality, gives
$$
 N(p)\le N(q)+\|g\|_\alpha\le N(q)+t(p,q).
$$
Here the last bound is the $\ell^\alpha$ versus $\ell^1$ inequality. Interchanging $p,q$ proves
$$
 |N(p)-N(q)|\le t(p,q).
\tag{8}
$$

Since $L$ is increasing, its lower endpoint $c=L(0+)=\inf_{x>0}L(x)$ is either finite or $-\infty$. When finite, $c<0$, so $F(z)=L(z^\alpha)$, extended by $F(0)=c$, is continuous on $[0,1]$. Let $\omega_F(t)=\sup\{|F(u)-F(v)|:u,v\in[0,1],\ |u-v|\le t\}$. Since $N(p),N(q)\in[0,1]$ and $W^{1-\alpha}\le2^{1-\alpha}$, (8) yields
$$
 \Omega(t)\le\frac{\omega_F(t)}{|L(2^{1-\alpha})|}.
\tag{9}
$$
This tends to zero by uniform continuity.

For the converse estimate, fix $u,v\in[0,1]$ with $|u-v|\le t$. Take the two vectors with first coordinates $u,v$ and constant remaining coordinates $(1-u)/(W-1),(1-v)/(W-1)$. They have distance $|u-v|$ and their power sums are
$$
 u^\alpha+(1-u)^\alpha(W-1)^{1-\alpha},
 \qquad v^\alpha+(1-v)^\alpha(W-1)^{1-\alpha}.
$$
Their $\ell^\alpha$ norms tend to $u,v$. Since the magnitude of the denominator in the normalized entropy change is at most $|c|$, each difference of the corresponding $F$-values is bounded by $|c|\Omega(t)$. Passing to the limit and taking the supremum gives the exact comparison
$$
 \frac{\omega_F(t)}{|c|}\le \Omega(t)
 \le\frac{\omega_F(t)}{|L(2^{1-\alpha})|}.
\tag{10}
$$

If $L(0+)=-\infty$, fix $0<t\le1$ and compare the uniform vector with the vector having first coordinate $t$ and remaining coordinates $(1-t)/(W-1)$. Their distance is $|t-1/W|\le t$ for all sufficiently large $W$. The latter's power sum is at least $t^\alpha>0$ and at most one; the uniform power sum tends to zero. Thus their normalized difference is
$$
 1-\frac{|L(P(q))|}{|L(W^{1-\alpha})|}
 \ge 1-\frac{|L(t^\alpha)|}{|L(W^{1-\alpha})|}\longrightarrow1.
$$
Consequently $\Omega(t)=1$, so stability fails. This proves the high-order equivalence and quantitative bounds.
$\square$

## Examples and relation to previous work

For the ordinary logarithm, the lower endpoint is $-\infty$ and $h(Ax)=\log(1+Ax)\le\log(1+x)+\log A$. Thus neither stability criterion holds, recovering the classical instability theorem for Rényi entropy [5].

For $0<\kappa<1$, the power group logarithm $L(x)=(x^\kappa-1)/\kappa$ is strictly increasing and strictly concave. It is bounded below by $-1/\kappa$. Moreover $h'(x)=(1+x)^{\kappa-1}$, hence for $x\ge1$,
$$
 x h'(x)\ge\tfrac12(1+x)^\kappa\ge\tfrac{\kappa}{2}h(x).
$$
It passes both criteria. For the Kaniadakis logarithm $L(x)=(x^\kappa-x^{-\kappa})/(2\kappa)$, also strictly increasing and strictly concave for $0<\kappa<1$, the low-order test holds since
$$
 h'(x)=\tfrac12\big[(1+x)^{\kappa-1}+(1+x)^{-\kappa-1}\big],
 \qquad xh'(x)\ge \tfrac{\kappa}{2}h(x)\quad(x\ge1).
$$
But its lower endpoint is $-\infty$, so it fails the high-order criterion. Here both logarithms are applied to the power sum, not summed separately over coordinates.

The non-trace-form Sharma–Mittal entropy [1, Eq. (12)] is
$$
 S_{q,r}(p)=\frac{(\sum_i p_i^q)^{(1-r)/(1-q)}-1}{1-r}.
$$
Whenever $q>0,\ q\ne1$, and $r=1-\kappa(1-q)$ with $0<\kappa<1$, this is exactly the power-log example above; it is stable for both orders. For example, $q=1/2,r=3/4$ gives $\kappa=1/2$, with neither parameter at a Rényi or Tsallis limit. Under the dimension-uniform Lesche definition in this note, the unqualified instability statement in [1, p. 4] cannot apply to this common parameter range: their Eq. (12) is the same entropy, and Eqs. (19)–(20), applied to all ordered pairs, use the same normalized difference with twice our distance. Their tolerance quantifier is unusually stated and uniformity in dimension is not spelled out. The comparison concerns the conventional dimension-uniform interpretation of those equations, not their separate thermodynamic or relative-entropy claims. Ilić, Korbel, Gupta and Scarfone [4, arXiv v1, p. 11] note that stability of this non-trace-form family still needed clarification. We consider only the subfamily satisfying Tempesta's strict-concavity hypothesis on the logarithm.

Rastegin [7, Eqs. (5), (8) and Section IV] studies the power-log family as unified entropies, using $s=\kappa$ in his notation, and allowing other real exponents $s$. His Eq. (38) gives stability in the thermodynamic limit for $q>1,s\ge1$ (outside the strictly concave positive-power range considered above). His Eqs. (39)--(44) already use Lesche's spikes to prove maximal failure for $s<0$, for both $0<q<1$ and $q>1$. These earlier results concern the power-log family; our criteria cover arbitrary group logarithms under the stated hypotheses, including $0<s<1$.

Ardil [2, Theorem 11, Eq. (23), and Theorem 36, pp. 641--642] also classifies the normalized Sharma--Mittal family. For $\beta=q\ne1$ his criterion is $\kappa=(1-r)/(1-q)>0$, with power moduli and maximal-failure spike examples in the unstable cases. This covers the power-log subfamily and its logarithmic limit, not arbitrary group logarithms.

Hanson and Datta [3, Theorem 3.1, Eq. (5), p. 4] prove a stronger sharp fixed-dimensional continuity bound for concave $(h,\phi)$-entropies, including the low-order $Z$-entropy, with outer function $L/(1-\alpha)$ and inner function $p^\alpha$. Only power sums at least one occur; the outer function can be extended below one by its supporting line of positive right slope there if needed. For $0<t<1-1/W$ equality occurs at the point mass and the spike used in (4), and beyond that distance the full range is attained. Thus the exact low-order fixed-dimensional value and its maximizer are known; our elementary estimates do not require that theorem. The present question is the uniformity over all dimensions, characterized by the dilation and derivative criteria, the maximal failure for general logarithms, and the separate high-order endpoint condition. Stability of trace-form sums of one-coordinate entropies does not imply stability for nonlinear functions of power sums.

## Spectral entropy

The same modulus holds for density matrices. In dimension $W$, let $p,q$ be the ordered eigenvalue lists of density matrices $\rho,\sigma$. By the Lidskii–Mirsky–Wielandt bound [6, Theorem 1.1 and Eq. (1.2), p. 378] with $k=W$,
$$
 \sum_i|p_i-q_i|\le\sum_i|\lambda_i(\rho-\sigma)|=\|\rho-\sigma\|_1 .
$$
Here the difference is Hermitian, whose singular values are the absolute eigenvalues. Hence spectral normalized changes at trace distance $\tfrac12\|\rho-\sigma\|_1\le t$ are included among the classical changes at total variation at most $t$.

Conversely any two classical probability vectors are realized by the diagonal density matrices with those entries. Their entropy values are unchanged by ordering, and the trace distance between the diagonal matrices equals the total variation of the original vectors. Therefore the sets of attainable normalized changes, not merely their upper bounds, coincide for every $t$. Taking suprema shows that all of the preceding stability criteria and estimates apply unchanged to spectral $Z$-entropies.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c647015cbf00ea79304b6e3cc10774099300e882/results/analysis-and-dynamical-systems/tempesta-lesche-stability-z-entropies/lean) verifies the entire classical theorem without additional hypotheses: maxima and normalization, both modulus comparisons, the literal liminf tests and right derivative, endpoint limits, and the three logarithm examples. For actual complex Hermitian positive semidefinite trace-one matrices, the sole explicit input is the Lidskii--Mirsky--Wielandt bound [6, Eq. (1.2)]. The eigenvalue probabilities, diagonal spectra with multiplicities and diagonal distance identity are checked.

The stronger weak-submajorization inequality and the Hermitian singular-value multiset identity have separately been formalized in [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Matrix/WielandtMirsky.lean#L945) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/6638e13fff1a583313badad272849def9887c779/TauCeti/Analysis/Matrix/SingularValues.lean#L383), respectively. Their full sums give the spectral bound; neither is imported to discharge the explicit input. All twenty-one modules were independently replayed and the thirty reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original endpoint criteria, the concentration examples and quantitative comparisons, and the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established spectral input, formal coverage and prior results. This is not human peer review.

## Revision history

The argument now uses secants, a multiplicative grid, a continuous endpoint extension and a detailed spectral transfer. The conclusion is unchanged; the continuity and power-log comparisons are expanded. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/60f3b9d4185ce86d7e1257dbfd122801cf6d7b82/results/analysis-and-dynamical-systems/tempesta-lesche-stability-z-entropies/note.pdf).

## References

**[1]** E. Aktürk, G. B. Bağcı and R. Sever. Is Sharma–Mittal entropy really a step beyond Tsallis and Rényi entropies? [arXiv:cond-mat/0703277v1](https://arxiv.org/abs/cond-mat/0703277v1), 2007

**[2]** Cemal Ardil. [Entropy Theory: A Three-Order Family of Reference Geometries, Effective State Numbers, and Logarithmic Representations on the Finite Simplex](https://publications.waset.org/10014837.pdf). *International Journal of Physical and Mathematical Sciences*, 20(12):631–652, 2026

**[3]** Eric P. Hanson and Nilanjana Datta. Tight uniform continuity bound for a family of entropies. [arXiv:1707.04249v2](https://arxiv.org/abs/1707.04249v2), 2017

**[4]** V. M. Ilić, J. Korbel, S. Gupta and A. M. Scarfone. An overview of generalized entropic forms. *EPL*, 133(5):50005, 2021. [doi:10.1209/0295-5075/133/50005](https://doi.org/10.1209/0295-5075/133/50005) · [arXiv:2102.10071v1](https://arxiv.org/abs/2102.10071v1)

**[5]** Bernhard Lesche. Instabilities of Rényi entropies. *Journal of Statistical Physics*, 27(2):419–422, 1982. [doi:10.1007/BF01008947](https://doi.org/10.1007/BF01008947)

**[6]** Chi-Kwong Li and Roy Mathias. The Lidskii–Mirsky–Wielandt theorem – additive and multiplicative versions. *Numerische Mathematik*, 81(3):377–413, 1999. [doi:10.1007/s002110050397](https://doi.org/10.1007/s002110050397)

**[7]** Alexey E. Rastegin. Some general properties of unified entropies. *Journal of Statistical Physics*, 143(6):1120–1135, 2011. [doi:10.1007/s10955-011-0231-x](https://doi.org/10.1007/s10955-011-0231-x) · [arXiv:1012.5356v3](https://arxiv.org/abs/1012.5356v3)

**[8]** Piergiulio Tempesta. Formal groups and $Z$-entropies. *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences*, 472(2195):20160143, 2016. [doi:10.1098/rspa.2016.0143](https://doi.org/10.1098/rspa.2016.0143) · [arXiv:1507.07436v4](https://arxiv.org/abs/1507.07436v4)
