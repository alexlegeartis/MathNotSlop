# Question and related work

After his bounded-density deviation estimate, Brunel (Brunel 2018, sec. 2.4, preprint p. 11) wrote:

> *It is not known whether a similar upper bound would hold without the assumption that $f\le M$ almost everywhere.*

His covering question there asks whether the usual exponential bound with exponent $(d-1)/2$ persists for *every* probability in the unit ball when distances are measured by symmetric-difference probability; see also (Brunel 2020) on missing mass. The unqualified answer is negative for familiar reasons. For example, every closed subset $F$ of the sphere is the trace of $\operatorname{conv}(F\cup\tfrac12B)$, by strict convexity. For normalized surface measure, equal-measure spherical slices with null boundaries and a binary code give arbitrarily large packings at fixed positive radius. A finite sample hull also misses full surface measure. We do not claim this obstruction as new. Bronshtein (Bronshtein 1976) gives the underlying Hausdorff entropy. Beta-polytope face formulas (Kabluchko, Thäle, and Zaporozhets 2020) already describe specific boundary-singular power families; Devroye (Devroye 1991) constructs planar laws with almost linear expected vertex count on subsequences. Bárány and coauthors (Bárány et al. 2020) bound missing mass for arbitrary measures in terms of wet parts. Our question is different: which rates are possible when the *values* of a density are fixed and their *positions* may change?

# One rearrangement for both extremal problems

Write $v$ for normalized volume on the Euclidean unit ball $B\subset\mathbb R^d$, $d\ge2$, and $a=(d-1)/2$. For a probability density $g$ against $v$, let $g^*$ be its decreasing rearrangement and $W(t)=\int_0^t g^*(s)\,ds$. Equivalently, take any continuous nondecreasing concave $W$ on $[0,1]$ with $W(0)=0$, $W(1)=1$. Set $$\mathcal{P}_W=\{\mu:\ \mu(B)=1,\ \mu(A)\le W(v(A))\text{ for every measurable } A\subset B\}.$$ For the compact convex sets in $B$, let $e_m(\mu)$ be the infimum of radii of covers by at most $\lfloor e^m\rfloor$ balls in distance $\mu(K\triangle L)$. For independent observations of law $\mu$, put $D_n=1-\mu(\operatorname{conv}(X_1,\ldots,X_n))$.



**Theorem 1**. *Define the outward law by $d\mu_\uparrow/dv=W'(1-|x|^d)$ almost everywhere. For sufficiently large $m,n$ (depending only on $d$), $$cW(m^{-1/a})\le e_m(\mu_\uparrow)
 \le\sup_{\mu\in\mathcal{P}_W}e_m(\mu)\le CW(m^{-1/a}).$$ There is a unique $m_n\in[1,n]$ such that $m_n=nW(m_n^{-1/a})$. Put $s_n=m_n/n$. For $x\ge0$, $$\sup_{\mu\in\mathcal{P}_W}\Pr_\mu\{D_n>Cs_n+x/n\}\le e^{-x},
 \qquad
 \Pr_{\mu_\uparrow}\{D_n<cs_n\}\le e^{-c'm_n}.$$ All constants are dimensional. If $W$ comes from $g$, the same worst orders hold over rearrangements of $g$ alone, both for entropy and for each fixed positive moment of $D_n$ after taking its root.*





*Proof.* Under $v$, $1-|x|^d$ is uniform and independent of direction. Hence the displayed density rearranges $g$ outward: the outer shell of volume $t$ has mass $W(t)$, and no set of that volume has greater mass. Continuity and concavity give $W(t)=\int_0^t W'$ also at the endpoints. Concavity gives $W(\delta t)\ge\delta W(t)$ for $0<\delta<1$, and $W(\min(1,Ct))\le C W(t)$ for $C\ge1$. The defining equation for $m_n$ intersects a strictly increasing and a nonincreasing continuous function; $W(t)\ge t$ gives $m_n\ge n^{a/(a+1)}$.

#### Upper bounds.

By (Bronshtein 1976) there is a Hausdorff $h$-net of size at most $\exp(C_0 h^{-a})$. If $L$ approximates $K$, let $U_L=(L+hB)\cap B$. Then $K\subset U_L\subset K+2hB$. The Steiner formula and monotonicity of intrinsic volumes bound $v(U_L\setminus K)$ and $v(K\triangle L)$ by $C_1h$ uniformly, including lower-dimensional $K$. With $h=(C_0/m)^{1/a}$ this proves the covering bound. For the sample hull use $h=m_n^{-1/a}$. If $D_n>T+W(\min(1,C_1h))$, all samples lie in one deterministic $U_L$ whose complement has mass greater than $T$. Union bounding over the net gives $\exp(C_0m_n-nT)$ for $0\le T\le1$ (the event is empty for $T>1$). Take $T=(C_0m_n+x)/n$.

#### Boundary caps.

The cap $C(u,h)=\{x\in B:x\cdot u>1-h\}$ has outward mass comparable to $h^aW(h)$, uniformly in $W$. Indeed its angular patch on all radii $r\in[1-h/2,1]$ contains an angular ball of radius $c\sqrt h$. Everywhere in its supporting shell $r\in[1-h,1]$ the patch lies in such a ball of radius $C\sqrt h$. These patches have surface fractions comparable to $h^a$ and the shells have volumes comparable to $h$; use the scaling bounds for $W$. Maximal angular packings give $M\asymp h^{-a}$ pairwise disjoint caps.

#### Lower bounds.

Removing any chosen caps from $B$ leaves a compact convex body. The distance between two such bodies is their Hamming distance times the mass of one cap. The binary cube has a family of $\exp(cM)$ words with distances at least $M/4$ (greedily discard successive Hamming balls). Take $h=\delta m^{-1/a}$ with fixed sufficiently small $\delta$ so that this family has more than $e^m$ members. Its separation is at least $c W(h)\ge c\delta W(m^{-1/a})$. For missing mass, instead take $h=\delta m_n^{-1/a}$. Choose $\delta$ so $M\ge8m_n$ and the caps’ union is in the outer shell of volume at most $m_n^{-1/a}$. Its binomial hit count has mean at most $m_n$. Except on an event of probability $\exp(-c'm_n)$ it has at most $2m_n$ hits. At least $3M/4$ caps are then empty; the defining halfspace excludes each empty open cap from the sample hull. Their mass gives $D_n\ge cW(h)\ge c\delta s_n$. Moment bounds follow by integration of the upper tail and the displayed lower probability. ◻



# Consequences

#### The rearrangement-invariant endpoint.

Write $t=m_n^{-1/a}$. Then $$n^{1/(a+1)}s_n=\bigl(W(t)/t\bigr)^{a/(a+1)}.$$ As $n\to\infty$, $t\to0$ and $W(t)/t\uparrow\|g\|_\infty$. Thus rearrangement-uniform rates of order $n^{-1/(a+1)}$ for missing mass and $m^{-1/a}$ for entropy hold exactly for bounded density-value laws. No pointwise lower bound for *every* arrangement is asserted.

#### Arbitrarily slow at every large sample size.

Given $\rho_n\downarrow0$, choose a nondecreasing step function $H:[0,1]\to[0,1]$ with $H(0+)=0$ and $H(n^{-1/a})\ge\min(1,\sqrt{\rho_n})$. Its concave majorant $$W(t)=\min\bigl(1,\inf_{0<s\le1}\{H(s)+t/s\}\bigr)$$ has $W(0)=0$, $W(1)=1$ and is continuous at zero by first fixing $s$ and then taking $s\downarrow0$. It majorizes $H$ by splitting $s<t$ from $s\ge t$. Replacing $W$ by $(W(t)+t)/2$ gives full support. Then $s_n=W(m_n^{-1/a})\ge W(n^{-1/a})\gg\rho_n$. The summable failure bounds imply $D_n/\rho_n\to\infty$ almost surely for one fixed density and nested samples (for positive $\rho_n$).

#### Strong $L^p$ example.

For $\|g\|_p\le L$, $1<p<\infty$, $L>1$, put $b=1-1/p$. Hölder’s inequality gives $W(t)\le Lt^b$, so the class-wide rates are $m^{-b/a}$ and $n^{-b/(a+b)}$. They are sharp: in the outer shell $E_h$ of volume $h$, take $g_h=1-\xi+(\xi/h)\mathbf1_{E_h}$, $\xi=c h^b$, $0<c\le\min(1/2,L-1)$. Then $\|g_h\|_p\le1+c$ and $W_h(h)\asymp_{L,p}h^b$. Take $h=m^{-1/a}$ for entropy and $h=n^{-1/(a+b)}$ for missing mass; in the latter case $nW_h(h)h^a\asymp1$, so monotonicity and concavity give the same order at the implicit scale. Each *fixed* $L^p$ density has $W(t)=o(t^b)$ by absolute continuity of $\int(g^*)^p$. Thus the matching constant belongs to the class, not to an individual strong-$L^p$ law.

# AI Usage

OpenAI Dot developed the rearrangement formulation, cap packing, probability bounds and the fixed-law and strong-$L^p$ consequences. No simulation or formal proof assistant was used.

# AI Reviewers

A separate OpenAI Dot review checked the net and cap scales, the single extremal density, the binomial lower tail argument, and the distinction between fixed-density and class-wide rates. This was an AI review, not human peer review.





Bárány, Imre, Matthieu Fradelizi, Xavier Goaoc, Alfredo Hubard, and Günter Rote. 2020. “Random Polytopes and the Wet Part for Arbitrary Probability Distributions.” *Annales Henri Lebesgue* 3. <https://doi.org/10.5802/ahl.44>.





Bronshtein, E. M. 1976. “$\varepsilon$-Entropy of Convex Sets and Functions.” *Siberian Mathematical Journal* 17: 393–98.





Brunel, Victor-Emmanuel. 2018. “Methods for Estimation of Convex Sets.” *Statistical Science* 33 (4). <https://doi.org/10.1214/18-STS669>.





———. 2020. “Deviation Inequalities for Random Polytopes in Arbitrary Convex Bodies.” *Bernoulli* 26: 2488–2502. <https://doi.org/10.3150/19-BEJ1164>.





Devroye, Luc. 1991. “On the Oscillation of the Expected Number of Extreme Points of a Random Set.” *Statistics & Probability Letters* 11: 281–86. <https://doi.org/10.1016/0167-7152(91)90036-Q>.





Kabluchko, Zakhar, Christoph Thäle, and Dmitry Zaporozhets. 2020. “Beta Polytopes and Poisson Polyhedra: $f$-Vectors and Angles.” *Advances in Mathematics* 374. <https://arxiv.org/abs/1805.01338>.




