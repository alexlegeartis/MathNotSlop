# One weighted X-ray can determine a planar convex body (1996)

[Original source](https://publi.math.unideb.hu/paper/285/download/10_5486_PMD_1996_1465.pdf#page=5) · [PDF](note.pdf).

## The conjecture

Kurusa’s paper (Kurusa 1996), p. 197, asks:

> For any three directions and any plane weight there exist convex bodies with the same generalized parallel beam X-ray pictures.

The bodies are understood to be distinct. The definitions on pp. 194–195 permit strictly positive locally integrable weights. Our density will even be positive, bounded and continuously differentiable.

For $\omega_\theta=(\cos\theta,\sin\theta)$, write a point on the line as $$z=r\omega_\theta+\lambda\omega_\theta^\perp.$$ Use the same plane density $w$ in every orientation: $$\mu(\lambda,\theta,r)=w(r\cos\theta-\lambda\sin\theta,r\sin\theta+\lambda\cos\theta).$$ Our density satisfies $w(x,y)=w(y,x)$. Consequently, even the literally printed plane-weight condition on p. 195, $$F(\theta,r)\mu(\lambda,\theta,r)
=\mu(r\cos\theta-\lambda\sin\theta,0,r\sin\theta+\lambda\cos\theta),$$ holds with $F=1$, since $\mu(a,0,b)=w(b,a)=w(a,b)$. The orientation reversal identity is immediate as well. Thus no coordinate convention or exceptional-line issue is needed.

## Construction and uniqueness

<div class="theorem">

**Theorem 1**. *For every sufficiently small $\varepsilon>0$, put $$T(t)=\sum_{j=0}^\infty2^{-j}\operatorname{dist}(2^jt,\mathbb Z),
\qquad
g(t)=1+\varepsilon\int_0^t\frac{1+T(s)}{1+s^2}\,ds,
\qquad
w(x,y)=\frac{g(x)+g(y)}2.$$ The bounded positive plane density $w$ belongs to $C^{1,\alpha}$ for all $0<\alpha<1$ and tends to $1$ in the global $C^1$ norm as $\varepsilon\to0$. Its weighted vertical X-ray, even given only almost everywhere, uniquely determines every planar compact convex body with nonempty interior.*

</div>

<div class="proof">

*Proof.* *The prescribed irregularity.* The Takagi series $T$ converges uniformly, with $0\leq T\leq1$. For a small increment $h$, split the series at $N=\lfloor\log_2(1/|h|)\rfloor$. The first $N$ terms are each $1$-Lipschitz and the tail is $O(2^{-N})$; thus $T$ is Hölder of every exponent below one.

It has no finite derivative anywhere. At a nondyadic point $t$, consider the nested dyadic intervals $[a_n,b_n]$ of length $2^{-n}$ containing $t$. All terms of index $j\geq n$ vanish at their endpoints. Consequently the secant slope is the sum of the slopes $\pm1$ of the first $n$ terms, and each successive slope changes by exactly $1$ in absolute value. If a finite derivative existed at $t$, these secants would converge to it, by expressing each as a weighted average of the two one-sided difference quotients at $t$. At a dyadic point $t$ the right-hand dyadic secants tend to $+\infty$, since all terms past a fixed index have slope $+1$ on the relevant intervals. A real function of bounded variation has a finite derivative almost everywhere, so $T$ is not BV on any nontrivial interval.

For $\varepsilon<1/(2\pi)$, we have $|g-1|\leq\pi\varepsilon$ and $$0<g'(t)=\varepsilon\frac{1+T(t)}{1+t^2}\leq2\varepsilon.$$ This proves positivity, strict monotonicity and the asserted regularity. Moreover, $g'$ is not BV on any nontrivial compact interval: multiplication by the smooth factor $(1+t^2)/\varepsilon$ and subtraction of $1$ would otherwise make $T$ BV.

*Fiber comparison.* Let $K,L$ have identical vertical weighted X-rays. Since $w>0$, their projection intervals coincide, say $[a,b]$. For $a<x<b$ their fibers are intervals $$[l_K(x),u_K(x)],\qquad[l_L(x),u_L(x)]$$ of positive length. The lower endpoints are convex and the upper ones concave, hence continuous and locally Lipschitz, with bounded BV derivatives almost everywhere on every interior compact interval. The weighted ray function is continuous on $(a,b)$, so equality almost everywhere implies equality everywhere there.

Take $G'=g$ and set $$\begin{aligned}
A(x)&=u_K(x)-l_K(x)-u_L(x)+l_L(x),\\
B(x)&=G(u_K(x))-G(l_K(x))-G(u_L(x))+G(l_L(x)).
\end{aligned}$$ The equality of weighted integrals gives $$g(x)A(x)+B(x)=0.$$ On every interior compact interval both $A$ and $B$ are Lipschitz and have bounded BV derivatives almost everywhere. For $B$ use the chain rule: the derivative of $G\circ u$ is $g(u)u'$, the product of a Lipschitz function and a bounded BV function, and likewise for each lower endpoint.

If $A$ were nonzero somewhere, a nontrivial compact interval would have $|A|\geq c>0$. There $g=-B/A$, whose almost-everywhere derivative $$g'=\frac{BA'-AB'}{A^2}$$ is BV by closure under products and multiplication by Lipschitz factors. A continuous function agreeing almost everywhere with a BV function is itself BV on every smaller compact interval, as follows by approximating the points of any finite partition by equality points. This contradicts the prescribed irregularity of $g'$. Hence $A=0$, and also $B=0$, throughout $(a,b)$.

The two fiber lengths now agree, say $\ell>0$. For fixed $\ell$, the function $$t\longmapsto G(t+\ell)-G(t)$$ is strictly increasing because $g$ is strictly increasing. Equality of $B$ therefore forces the lower endpoints to agree, and then the upper endpoints do too. Each convex body is the closure of its fibers over $(a,b)$, by taking convex combinations with an interior point. Thus $K=L$. ◻

</div>

By symmetry the horizontal direction works too. In particular any triple containing the vertical direction contradicts the universal conjecture.

## Sharpness of the regularity threshold for one direction

<div class="theorem">

**Theorem 2**. *For every strictly positive locally $C^{1,1}$ plane density and any single prescribed direction, there exist distinct planar convex bodies with identical weighted X-rays in that direction.*

</div>

<div class="proof">

*Proof.* Rotate the direction to vertical. Start with the unit disk, whose fibers have lower and upper endpoints $$l(x)=-\sqrt{1-x^2},\qquad u(x)=\sqrt{1-x^2}.$$ Choose a nonzero smooth bump $f$ supported in an interval strictly inside $(-1,1)$. Put $l_\eta=l+\eta f$ and determine $u_\eta$ near $u$ by $$\int_{l_\eta(x)}^{u_\eta(x)}w(x,y)\,dy
=\int_{l(x)}^{u(x)}w(x,y)\,dy.$$ The uniform lower bound for $w$ on a compact rectangle containing the relevant chords gives existence and uniqueness for small $\eta$, and $\|u_\eta-u\|_\infty=O(|\eta|)$. Outside the bump support both endpoints are unchanged. On a larger compact interval $J\subset(-1,1)$, implicit differentiation gives $$w(x,u_\eta)u_\eta'-w(x,l_\eta)l_\eta'
+\int_{l_\eta}^{u_\eta}w_x(x,y)\,dy
=\frac{d}{dx}\int_l^u w(x,y)\,dy.$$ The denominator $w(x,u_\eta)$ has a positive lower bound. This equation gives $C^{1,1}$ regularity on $J$ and $\|u_\eta'-u'\|_\infty=O(|\eta|)$ by subtracting its unperturbed version.

For either endpoint pair $L,U$, the second derivative of its weighted chord mass is, almost everywhere, $$\begin{aligned}
&w(x,U)U''-w(x,L)L''
+w_y(x,U)(U')^2-w_y(x,L)(L')^2\\
&\qquad +2w_x(x,U)U'-2w_x(x,L)L'
+\int_L^U w_{xx}(x,y)\,dy .
\end{aligned}$$ For the last term the formula follows by Fubini and dominated convergence, using the locally uniform Lipschitz bound for $w_x$ and treating the moving endpoints separately. Compare the perturbed and unperturbed second derivatives, which must be identical. Their integral terms differ by $O(|\eta|)$ because $w_{xx}$ is locally essentially bounded and the changed endpoint intervals have lengths $O(|\eta|)$. Every other difference, except the term with $u_\eta''-u''$, is $O(|\eta|)$ by the preceding estimates, the local Lipschitz bounds for the first derivatives of $w$, and $l_\eta''-l''=\eta f''$. Dividing by $w(x,u_\eta)$ gives $$\|u_\eta''-u''\|_{L^\infty(J)}=O(|\eta|).$$ Since $u''\leq-1$ and $l''\geq1$, the perturbed upper endpoint remains concave and the lower endpoint convex for sufficiently small nonzero $\eta$. The endpoints are unmodified near $\pm1$ and match their original derivatives outside the bump support. Their fibers therefore define a distinct convex body with the same weighted X-ray. When the density is smooth, the implicit construction gives a smooth perturbed boundary with positive curvature. ◻

</div>

Theorem 2 is a separate sharpness observation for *one* direction. Neither theorem resolves Kurusa’s subsequent special exponential-weight and constant-curvature questions on p. 198, or the three-direction problem restricted to smooth weights.

#### Related work and priority.

The classical unweighted parallel-beam uniqueness problem is substantially different (Gardner 2006). The mechanism here needs the prescribed non-BV derivative and the regularity of convex chord endpoints, so it does not contradict the usual unweighted results or imply uniqueness for arbitrary measurable sets. Targeted searches and a complete official Left to Solve export ($88{,}382$ rows, 25 December 2026) found no exact prior resolution. No absolute historical priority is asserted.

## AI Usage

OpenAI Dot generated the mathematical constructions, proofs, literature checks and manuscript draft autonomously.

## AI Reviewers

A separate coordinating OpenAI Dot independently checked the original source, the weight convention, the BV and quotient argument, and the $C^{1,1}$ fiber perturbation on 25 December 2026. No formal proof-assistant verification or independent human review is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-gardner" class="csl-entry">

Gardner, Richard J. 2006. *Geometric Tomography*. 2nd ed. Cambridge University Press.

</div>

<div id="ref-kurusa" class="csl-entry">

Kurusa, Árpád. 1996. “Generalized x-Ray Pictures.” *Publicationes Mathematicae Debrecen* 48: 193–99. <https://doi.org/10.5486/PMD.1996.1465>.

</div>

</div>
