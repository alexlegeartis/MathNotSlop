# Question and interval reformulation

Problem 3 in Section 9D of (Kufner, Maligranda, and Persson 2007, Eq. (9.23)) asks for the weights and exponents for which $$\left(\int_0^\infty\int_0^\infty |f(x)-f(y)|^q u(x,y)\,dxdy\right)^{1/q}
 \le C\left(\int_0^\infty |f'(s)|^p v(s)\,ds\right)^{1/p}.$$ We take $0<p,q<\infty$, nonnegative measurable weights finite almost everywhere, and locally absolutely continuous $f$. Let $\nu$ be the measure on intervals $I=(x,y)$ with $0<x<y<\infty$ and density $u(x,y)+u(y,x)$ in $(x,y)$. Define $Th(I)=\int_I h(s)\,ds$. The inequality is equivalent to boundedness of $T$ on nonnegative $h$ from $L^p(v\,ds)$ into $L^q(\nu)$. Indeed the derivative bounds each difference by $T|f'|$, while for nonnegative locally integrable $h$ its primitive attains every such difference. General nonnegative $h$ follow by truncation of support and values and monotone convergence.

If $\nu=0$ the inequality is trivial. Otherwise a necessary condition, used throughout, is $$\nu\{I: |I\cap\{v=0\}|>0\}=0 .$$ This follows by a zero-cost indicator test (and is sufficient to discard the zero set).

# Classification for $p>1$

On $\{v>0\}$ set $d\sigma=v^{-1/(p-1)}ds$ and discard the zero set. In addition to the zero-set condition it is necessary that almost every interval for $\nu$ has finite positive $\sigma$ measure. More precisely one may restrict to the open components $G$ on which $\sigma$ is locally finite and $v>0$ almost everywhere. To justify this restriction, any interval meeting a point of nonlocal finiteness in its interior contains a rational compact subinterval $J$ of infinite $\sigma$ measure. Test with $g=1_E$ for finite $\sigma$-measure subsets $E\subset J$ increasing to infinite measure, using $h=g v^{-1/(p-1)}$ and truncations if needed. The ratio on every interval containing $J$ tends to infinity. Thus such intervals have $\nu$ measure zero. Intervals ending at component endpoints are null by absolute continuity of $\nu$. The zero-set condition excludes any interval with positive zero-set measure. The same rational-interval argument restricts to the union of open intervals where $v>0$ almost everywhere. Hence on the effective components $\sigma$ is positive and locally finite and its cumulative measure coordinate is an increasing continuous change of variable. For $g=h v^{1/(p-1)}$, $Th=\int_Ig\,d\sigma$ and the input norm equals $\|g\|_{L^p(\sigma)}$. Let $M_\sigma$ be the uncentered interval maximal function on these components. In the cumulative measure coordinate it is the ordinary one-dimensional maximal function, bounded on $L^r(\sigma)$ for $r>1$.



**Theorem 1**. *Under these necessary support conditions the inequality holds for $p>1$ precisely as follows:*

1.  *If $q\ge p$, then $$A=\sup_{J}\left(\sigma(J)^{-q/p}
           \int_{I\subset J}\sigma(I)^q\,d\nu(I)\right)^{1/q}<\infty,$$ where $J$ ranges over finite positive $\sigma$ intervals in the effective components.*

2.  *If $0<q<p$, then the balayage $$B(s)=\int_{I\ni s}\sigma(I)^{q-1}\,d\nu(I)$$ belongs to $L^{p/(p-q)}(\sigma)$.*

*The two quantities control the constant up to factors depending only on the exponents.*





*Proof.* Write $d\mu(I)=\sigma(I)^q d\nu(I)$, so $\|Th\|_q^q=\int(\operatorname{avg}_I g)^q\,d\mu(I)$. For $q\ge p$, necessity is testing $g=1_J$. For sufficiency, every interval with average greater than $\lambda$ lies in $E_\lambda=\{M_\sigma g>\lambda\}$. Its interval components $J_j$ in the measure coordinate give $$\mu\{I:\operatorname{avg}_I g>\lambda\}\le
 A^q\sum_j\sigma(J_j)^{q/p}\le A^q \sigma(E_\lambda)^{q/p}.$$ The estimate also follows by exhaustion for unbounded components. Layer cake and $\lambda^p\sigma(E_\lambda)\le\|M_\sigma g\|_p^p$ give $$\int(\operatorname{avg}_I g)^q\,d\mu
 \le A^q(q/p)\|M_\sigma g\|_p^q .$$ Apply maximal boundedness.

For $0<q<p$, $\operatorname{avg}_I g\le\inf_{s\in I}M_\sigma g(s)$ implies $$\int(\operatorname{avg}_I g)^q d\mu
 \le\int B(s)(M_\sigma g(s))^q d\sigma(s)
 \le\|B\|_{p/(p-q)}\|M_\sigma g\|_p^q.$$ Conversely test the assumed bound with $g=(M_\sigma F)^{1/q}$ for nonnegative $F\in L^{p/q}(\sigma)$. For every $s\in I$, $M_\sigma F(s)\ge\operatorname{avg}_I F$. Thus $$\int B F\,d\sigma=\int\operatorname{avg}_I F\,d\mu
 \le C^q\|M_\sigma F\|_{p/q}.$$ Duality and maximal boundedness yield exactly the asserted integrability. The proofs are elementary positive interval versions of classical Carleson and balayage embedding arguments (Luecking 1991). ◻



# The endpoint $p=1$

For $q\ge1$, the exact constant is $$C=\operatorname*{ess\,sup}_{v(s)>0}
 \frac{\nu\{I:s\in I\}^{1/q}}{v(s)} .$$ Sufficiency follows directly by Minkowski’s integral inequality. For necessity at almost every $s$, take shrinking neighborhoods with positive-measure subsets $E$ on which $|v-v(s)|$ is arbitrarily small, and test $h=1_E/\int_Ev$. Such sets exist at density points of weight level sets (or Lebesgue points for locally integrable weights). Every interval containing $s$ eventually contains $E$. Fatou and the shrinking level-set tolerance yield the claimed bound.

For $0<q<1$, one has the exact factorization criterion and sharp constant $$C=\inf_{w>0}
 \left(\int w^{-q/(1-q)}d\nu\right)^{(1-q)/q}
 \operatorname*{ess\,sup}_{v(s)>0}
 \frac{\int_{I\ni s} w(I)d\nu(I)}{v(s)} .$$ Hölder applied to $(Th\cdot w)^q w^{-q}$ proves sufficiency. We include a direct positive factorization proof for necessity. Let $U=\{Th:h\ge0,\|h\|_{L^1(v)}\le1\}$; it is convex, and let $K^q=\sup_{z\in U}\int z^q\,d\nu<\infty$. If $\nu$ is nontrivial then $K>0$. For a maximizing sequence $z_n$, the integrated concavity midpoint gap tends to zero as $n,m\to\infty$, since their midpoint belongs to $U$. On the set $|z_n^q-z_m^q|>\delta(z_n^q+z_m^q)$ the gap is at least $c_{q,\delta}(z_n^q+z_m^q)$ by strict concavity and a compact ratio argument. On its complement the integrated difference is at most $2\delta K^q$. Thus $z_n^q$ is Cauchy in $L^1(\nu)$. Pass to a subsequence with pointwise limit $z_*$ and $\int z_*^q=K^q$.

By Fatou, $\int[(1-\theta)z_*+\theta z]^q\le K^q$ for every $z\in U$, $0<\theta<1$. Right differentiation at $\theta=0$ using Fatou (negative part bounded by a constant times $z_*^q$ for $\theta\le1/2$) gives $\int z_*^{q-1}z\,d\nu\le K^q$, interpreted as infinite if $z_*=0<z$. A strictly positive, finite-input-norm test $h$ on the effective region gives $Th>0$ almost everywhere, hence $z_*>0$ there with respect to $\nu$. Choose $w=z_*^{q-1}$. Then $\int w^{-q/(1-q)}d\nu=K^q$. Tonelli and the preceding inequality for all $h$ show that the flux essential supremum is at most $K^q$. The proposed factorized value is at most $K$, proving equality. This is the classical positive-operator factorization mechanism, here supplied with a direct proof and interval flux formula.

# The range $0<p<1$

If $\nu\ne0$, some rational compact interval $J$ is strictly inside intervals of a set of positive $\nu$ measure. Choose measurable $E\subset J$ of arbitrarily small positive Lebesgue measure on which $v$ is bounded by a fixed constant, possible since $v$ is finite almost everywhere. Test $h=1_E/|E|$. Every interval enclosing $J$ has integral one, while the input $L^p(v)$ norm tends to zero because $\|h\|_p^p\le C|E|^{1-p}$. Thus no nontrivial $\nu$ can satisfy the inequality.

# Scope and related work

The direct two-variable estimates in (Heinig and Sinnamon 1998; Nasyrova and Ushakova 2015) give separate necessary and sufficient conditions; the interval embedding method here produces equivalence and covers the endpoint and sublinear ranges. The classical embedding and factorization mechanisms are credited. This is a proof via reduction, not a novelty claim for the maximal-function or Carleson embedding principles themselves.

# AI Usage

An OpenAI Dot mathematical research agent developed the interval reduction, exact criteria, endpoint factorization and irregular-weight exclusions. OpenAI Dot prepared the manuscript.

# AI Reviewers

Independent OpenAI Dot mathematical review checked the support conditions, maximal-function arguments, duality and positive concavity factorization. No human or proof-assistant review is claimed.





Heinig, H. P., and Gord Sinnamon. 1998. “Mapping Properties of Integral Averaging Operators.” *Studia Mathematica* 129: 157–77. <https://www.math.uwo.ca/faculty/sinnamon/pdf/heinsin1.pdf>.





Kufner, Alois, Lech Maligranda, and Lars-Erik Persson. 2007. *The Hardy Inequality: About Its History and Some Related Results*. Plzeň: Vydavatelský servis.





Luecking, Daniel H. 1991. “Embedding Derivatives of Hardy Spaces into Lebesgue Spaces.” *Proceedings of the London Mathematical Society* 63: 595–619. <https://doi.org/10.1112/plms/s3-63.3.595>.





Nasyrova, Maria G., and Elena P. Ushakova. 2015. “Hardy–Steklov Operators and Embedding Inequalities of Sobolev Type.” <https://arxiv.org/abs/1503.06518>.




