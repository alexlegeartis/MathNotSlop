# Questions and related work

Writing $R_i$ for the successive upper records of an iid sequence, Yanev (Yanev 2011, 235) asked, after treating one- and two-spacing conditioning of sums of transformed records:

> *The general case of non-adjacent covariates remains an open problem.*

His subsequent single-record theorem (Yanev 2012, remark following the theorem) imposed an endpoint derivative of order $k+2r-1$ when $r\ge3$ and conjectured that order $k+r$ suffices. Here $k,r$ are the respective distances from the conditioned record to its two conditioning records. These are related but distinct questions. The exponential record spacings, the adjacent-record and certain nonadjacent-record characterizations, and the beta form of the regression are prior work (Yanev 2011, 2012, 2017). In particular, Yanev’s 2017 reformulation (Yanev 2017, sec. 4) retains the strong regularity assumptions. What is needed is the converse for a change of clock, not a new order-statistic representation.

# A rigidity theorem for interval averages

Let $w$ be a polynomial density on $[0,1]$, positive on $(0,1)$. Write $p-1,q-1$ for its orders of vanishing at $0,1$, respectively, using zero for a nonzero endpoint value. For a strictly increasing continuous $H$ on an interval $I$ define $$B_H(f;u,v)=\int_u^v f(x)\,w\!\left(\frac{H(x)-H(u)}{H(v)-H(u)}\right)
                    \frac{dH(x)}{H(v)-H(u)},\qquad u<v.$$



**Theorem 1**. *If $H\in C^{\max(3,p,q)}(I)$ and $f$ is continuous, then $B_H(f;u,v)=B_{\mathrm{id}}(f;u,v)$ on every subinterval if and only if $H$ is affine or $f$ is constant.*





*Proof.* Both sufficient conditions are immediate. If $H$ is not affine, there is an open interval $J$ where $h=H'>0$ and $H''\ne0$: a differentiable nonnegative $h$ has zero derivative at any interior zero. Put $c=H''/(2h)$ on $J$. The normalized clock on $[x,x+\ell]$ is $$T(z)=\frac{H(x+\ell z)-H(x)}{H(x+\ell)-H(x)}
     =z+\ell c(x)(z^2-z)+O(\ell^2).$$ Its $z$-derivative is $1+\ell c(x)(2z-1)+O(\ell^2)$, uniformly for $z\in[0,1]$ and $x$ on compact subsets of $J$. Consequently $$w(T)T'-w(z)=\ell c(x)D(z)+O(\ell^2),\qquad
 D(z)=\big[(z^2-z)w(z)\big]'.$$ The two densities have equal mass, so subtract $f(x)$ before integrating against their difference. Multiply the resulting identity by a compactly supported $C^1$ test $\phi(x)$ and divide the double integral by $\ell^2$. The error is $O(\omega_f(\ell))=o(1)$ on the compact support. Moving the translation $x\mapsto x+\ell z$ onto the test function gives $$0=-\int f(x)(c\phi)'(x)\,dx\int_0^1 zD(z)\,dz.$$ The last factor is $\int_0^1 z(1-z)w(z)\,dz>0$. Taking $\phi=\psi/c$ proves $f'=0$ in distributions on $J$. Thus $f$ is constant there. If $f$ is differentiable on $J$, already $H\in C^2$ suffices for this step: use $f(x+\ell z)-f(x)=\ell zf'(x)+o(\ell)$ in the pointwise density identity to obtain $c(x)f'(x)=0$.

To propagate the constant, suppose its maximal interval containing $J$ ends at an interior point $b$ on the right. Choose $u\in J$ such that $$\frac{H(b)-H(u)}{b-u}\ne h(b);$$ otherwise $H$ is affine on $J$. Let $K(v,x)$ be the difference of the two densities with respect to $dx$ with this fixed anchor $u$, and put $G(x)=f(x)-f(b)$. For $v\ge b$ close to $b$ we have $\int_b^v K(v,x)G(x)\,dx=0$. The kernel has continuous partial derivatives in $v$ through order $q$. On the diagonal they vanish through order $q-2$, whereas, writing $w(z)=A(1-z)^{q-1}+O((1-z)^q)$, $$(\partial_v^{q-1}K)(v,v)=A(q-1)!
 \left[\left(\frac{h(v)}{H(v)-H(u)}\right)^q-\left(\frac{1}{v-u}\right)^q\right].$$ This stays bounded away from zero near $b$. Differentiating the integral identity $q$ times therefore gives $|G(v)|\le C\int_b^v |G(x)|\,dx$. Gronwall’s inequality extends the constant past $b$. The left endpoint follows on reflecting both coordinates and replacing $w(z)$ by $w(1-z)$, with $p$ in place of $q$. In particular, propagation only to the left uses just $p$ derivatives of $H$. ◻



# The record bridge

Put $H=-\log(1-F)$ for a continuous parent distribution $F$. On the hazard scale the record increments are independent unit exponentials: given a current hazard record, the next record is an independent draw above it, hence has a unit-exponential excess. Given two record endpoints $a<b$ in *rank*, the $d-1=b-a-1$ intermediate points in hazard coordinates are therefore uniform order statistics between the two hazard levels; this follows by conditioning the exponential spacings on their sum. For nonnegative weights $c_j$ summing to one on a selection of internal ranks $1\le j<d$, the transformed linear statistic $\sum_j c_j f(R_{a+j})$ thus has conditional expectation $B_H$, with $$w(z)=(d-1)\sum_j c_j {d-2\choose j-1}z^{j-1}(1-z)^{d-1-j},
 \qquad m=\int_0^1 zw(z)\,dz=\sum_j c_j j/d .$$ The prediction for an exponential parent is $B_{\mathrm{id}}$. Both sides are continuous in the conditioning values on full-support intervals, so an a.e. identity there suffices.



**Corollary 2**. *For a nondegenerate continuous parent law, and any such positive weighted selection of intermediate records, its ordinary conditional mean is $(1-m)u+mv$ given endpoints $u,v$ if and only if the parent is shifted exponential.*





*Proof.* Let $Q$ be its hazard quantile. The identity says for almost every $0<A<B$ that $$\int_0^1 Q(A+(B-A)z)w(z)\,dz=(1-m)Q(A)+mQ(B).$$ The endpoint pair in hazard coordinates has a positive joint density on this cone. For almost every fixed $A$, the left side is continuous in $B>A$, by changing variables to the integration point and using local boundedness of the monotone $Q$. Since $0<m<1$, this provides a continuous version of $Q$ there. Patching along $A\downarrow0$ gives a continuous version on $(0,\infty)$ and the identity then holds for all pairs. If $Q$ is not affine, some chord has a strict excursion on one side: take a component of the set where $Q$ lies strictly above or below a chord witnessing noncollinearity. On this component $Q$ has the same endpoint values as the chord but a strictly different integral. This is impossible since the displayed identity holds for affine functions. Thus $Q(A)=l+cA$, $c>0$, as required. ◻



#### The sums question.

The formulas apply to any consecutive block, with any numbers of unobserved intervening records on either side. For the transformed sum under the assumptions of (Yanev 2011, Thm. 2), the test is $C^1$ with $f'(0+)\ne0$, hence strictly monotone initially. If $H$ is nonaffine there, choose a one-sided chord excursion of $H$ as above. The hazard-coordinate quantile on this excursion lies strictly on one side of the linear quantile at every interior probability. Strict monotonicity of $f$ contradicts equality of the averages. Equivalently, on an initially curved interval the pointwise $C^2$ argument proves $f'=0$. This excludes the putative nonexponential law with the paper’s initial nonconstant-hazard condition, for all rank gaps. The exponential direction is verified separately: its hazard is constant, not nowhere constant. For the paper’s block $R_2,\ldots,R_n$ given $R_1$ and any later right endpoint, $p=1$: under a strictly increasing $C^2$ clock, even curvature *away* from the origin creates a constant test interval that propagates all the way left, contradicting $f'(0+)\ne0$. For arbitrary two-sided gaps without the initial restriction Theorem <a href="#rigid" data-reference-type="ref" data-reference="rigid">1</a> supplies the stated smooth-clock version; a globally strictly monotone test needs only a strictly increasing continuous clock by the chord argument.

#### The endpoint-derivative conjecture.

For a single record $R_n$ given $R_{n-k},R_{n+r}$, $w$ is the $\operatorname{Beta}(k,r)$ density and the observable in (Yanev 2012, Eq. (2)) is $f=g^{(k+r-1)}$. Indeed $M(u,v)=(g(v)-g(u))/(v-u)=\int_0^1g'(u+(v-u)z)\,dz$: taking $k-1$ derivatives in $v$ and $r-1$ in $u$ gives precisely this beta weight up to its normalizing constant. For $r\ge3$, Yanev already assumes $F\in C^{\max(k,r)}$ in the interior, which supplies the smoothness required in Theorem <a href="#rigid" data-reference-type="ref" data-reference="rigid">1</a>. His condition (v) prevents $f$ from being constant on any initial interval: otherwise $g$ there has degree at most $k+r-1$, making the mixed derivative of $M$ of total order $k+r-1$ vanish. One can work entirely in the initial interval of positive hazard given by condition (iii): any curved subinterval there, as in his nonexponential alternative (ii), forces $f$ to be constant down to the lower endpoint. This contradicts (v), without conditioning on a gap of the support. Thus (vi) can be *removed*, and in particular the proposed weakening is sufficient. When $r=2$, the proposed bound was already Yanev’s stated assumption. No claim is made for arbitrary rough changes of clock and arbitrary nonmonotone tests.

# AI Usage

OpenAI Dot developed the interval-average formulation, short-interval and Volterra arguments, and the chord proof for arbitrary continuous parent laws. The exponential record representation and beta conditional kernels were taken from established record theory and the cited papers.

# AI Reviewers

A separate OpenAI Dot agent checked the weak expansion, the endpoint coefficient and Gronwall step, the quantile continuity and chord argument, and the exact scope of the two original questions. This is not a human review or a proof-assistant verification.





Yanev, George P. 2011. “Characterizations of Exponential Distribution via Conditional Expectations of Record Values.” *Pliska Studia Mathematica Bulgarica* 20: 233–42. <https://arxiv.org/abs/1010.3668>.





———. 2012. “Characterization of Exponential Distribution via Regression of One Record Value on Two Non-Adjacent Record Values.” *Metrika* 75: 743–60. <https://doi.org/10.1007/s00184-011-0350-z>.





———. 2017. “Characterization of Exponential Distribution Through Bivariate Regression of Record Values Revisited.” *Journal of Applied Statistical Science* 22 (3). <https://arxiv.org/abs/1702.06195>.




