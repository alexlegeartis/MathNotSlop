#### Original question.

Aldous (Aldous 2012, Open Problem 31) asks for local finiteness of the traffic measure on $\mathcal E(\infty,1)$ for $2<\beta<4$, “perhaps under regularity assumptions on the SIRSN”. The journal version (Aldous 2014, Open Problem 5) asks for sigma-finiteness of the measure on the union of scales and for its scaling law. We prove these conclusions with bounded stretch; we do not assert the unrestricted journal statement.

#### Setup.

Write $R(x,y)$ for the routes of a scale-invariant random spatial network, assumed to have a jointly measurable realization with simple rectifiable routes. An independent space-time Poisson process supplies an increasing family of endpoint sets $\Xi(\lambda)$. For $s>0$, let $E_s=\mathcal E(\infty,s)$ be the union over all sampled pairs of the portions of their routes outside the two open radius-$s$ endpoint disks. Aldous’s hypotheses and scaling law give $$\mathbb E\mathcal H^1(E_s\cap K)=
       \frac{p(1)}{s}\operatorname{area}(K), \qquad p(1)<\infty,$$ for bounded Borel sets $K$. Put $E_*=\bigcup_{j\ge1}E_{1/j}$. For $i=s$ or $i=*$, set $$\tau_i(K)=\int_{\mathbb R^2}\!\!\int_{\mathbb R^2}
       |x-y|^{-\beta}\mathcal H^1(R(x,y)\cap E_i\cap K)\,dy\,dx .$$



**Theorem 1**. *Assume $\operatorname{len}R(x,y)\le C|x-y|$ almost surely for Lebesgue-a.e. pair, for a fixed finite $C$. For $2<\beta<4$, almost surely every $\tau_s$ is locally finite. The increasing limit $\tau_*$ is sigma-finite, and its pushforward under $\sigma_c:x\mapsto cx$ has law $c^{\beta-5}\tau_*$. For $3\le\beta<4$, nevertheless, $\tau_*$ is infinite on every nonempty open ball.*



Aldous’s main binary hierarchy satisfies the stretch hypothesis by Proposition 2 and Section 3.7 of the preprint (Aldous 2012). Its jointly measurable routes arise from the dyadic approximations in Proposition 9 and the measurable transformations of Section 3.7.



*Proof.* *Sampled and nonsampled endpoints.* For a fixed $s>0$, add an independent intensity-one Poisson endpoint set $\Pi$ to the sampled sets. The enlarged limiting road set $E_s'$ contains $E_s$, and the enlarged process at each finite $\lambda$ uses a Poisson sample of intensity $\lambda+1$. Thus the expected local lengths of $E_s$ and $E_s'$ agree, and $\mathcal H^1((E_s'\setminus E_s)\cap K)=0$ almost surely on bounded $K$. Every route between two points of $\Pi$ has its portion outside the endpoint disks in $E'_s$. Conditioning on the routing and the original sample, the factorial moment formula for $\Pi$ now implies that, for Lebesgue-a.e. pair, the portion outside its endpoint disks is in $E_s$ up to a set of length zero. Apply this with a countable exhaustion of bounded $K$ and with integer and reciprocal-integer cutoffs simultaneously.

*Distant endpoint pairs.* Fix a compact set $K$ and let $K^+$ be its closed one-neighborhood. If a route meeting $K$ has both endpoints farther than $m+1$ from $K$, follow its first unit of arclength from a point of intersection with $K$ toward one endpoint. The subarc stays within $K^+$ and at distance at least $m$ from both endpoints. For a.e. pair as above, $\mathcal H^1(E_m\cap K^+)\ge1$ would follow. The probability of this inequality is $O(1/m)$ by the mean length bound. Markov’s inequality and Borel–Cantelli along dyadic $m$ give a finite random radius $M$ so that, for a.e. pair visiting $K$, at least one endpoint belongs to the closed $M$-neighborhood $K^{+M}$. The contribution of displacements with $|x-y|\ge\varepsilon>0$ to $\tau_s(K)$ is therefore at most $$2\operatorname{area}(K^{+M})\mathcal H^1(E_s\cap K)
     \int_{|z|\ge\varepsilon}|z|^{-\beta}\,dz,$$ which is finite for $\beta>2$.

*Nearby endpoint pairs.* For $0<\delta<\min(1,s/2)$, the $\delta$-neighborhood of $E_s\cap K$ has area at most a constant times $\delta\mathcal H^1(E_{s/2}\cap K^+)$. To see this, take a maximal $\delta$-separated family in $E_s\cap K$. Around each point the ball of radius $\delta/4$ contains a portion of its witnessing route of length at least $\delta/4$, which stays in $E_{s/2}\cap K^+$. These balls are disjoint, so there are at most $4\mathcal H^1(E_{s/2}\cap K^+)/\delta$ centers. The balls of radius $2\delta$ cover the neighborhood.

For a small dyadic displacement shell $r\le|x-y|<2r$, any route contributing to $\tau_s(K)$ has length at most $2Cr$ and puts $x$ in the $2Cr$-neighborhood just estimated. Integrating the starting point costs $O(r\mathcal H^1(E_{s/2}\cap K^+))$, and integrating the weighted displacements costs $O(r^{2-\beta})$. The total shell contribution is at most $O(r^{4-\beta}\mathcal H^1(E_{s/2}\cap K^+))$. Summing proves local finiteness for $\beta<4$. The statement for all $s$ follows from the countable reciprocal-integer cutoffs and nestedness.

*All scales.* The sets $E_{1/j}$ intersected with bounded balls give a countable cover of $E_*$ by sets of finite $\tau_*$ measure, since on $E_{1/j}$ the measures $\tau_*$ and $\tau_{1/j}$ agree. The complement of $E_*$ has zero measure. For the scaling law, write $R^c$ for the route field obtained by rescaling space by $c$. In the double integral for traffic, areas contribute $c^4$, route length contributes $c$, and the displacement weight contributes $c^{-\beta}$. Thus $\tau_*^{R^c}=c^{5-\beta}(\sigma_c)_\#\tau_*^R$. The law of the route field is unchanged by rescaling, proving the formula.

Finally, for a.e. pair the interior of its route is in $E_*$ up to a set of length zero, by the nonsampled-endpoint result at all reciprocal cutoffs. Let $x$ range over an inner ball and take $|x-y|$ sufficiently small. Bounded stretch keeps the entire route inside the enclosing ball; it contributes length at least $|x-y|$. The resulting lower bound contains a positive constant times $\int_0^\varepsilon r^{2-\beta}\,dr$, which diverges for $\beta\ge3$. Local finiteness on every fixed slice therefore does not extend to Euclidean local finiteness without a cutoff. ◻



# Related Work

The preprint formulates scale-local finiteness; the journal formulation asks for sigma-finiteness and scale equivariance. The proof uses the bounded-stretch example in the same paper and does not establish the unrestricted journal question.

# AI Usage

An OpenAI research agent derived the local packing estimate, the distant-endpoint cutoff and the connection between the sampled roads and Lebesgue-a.e. traffic pairs.

# AI Reviewers

An independent OpenAI review checked the Poisson augmentation, the packing and shell estimates, and the distinction between local finiteness and sigma-finiteness in the original and journal formulations.





Aldous, David J. 2012. “Scale-Invariant Random Spatial Networks.” <https://arxiv.org/pdf/1204.0817v1#page=49>.





———. 2014. “Scale-Invariant Random Spatial Networks.” *Electronic Journal of Probability* 19 (15): 1–41. <https://doi.org/10.1214/EJP.v19-2920>.




