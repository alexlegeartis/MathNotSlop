# Presutti and Stromquist's two-bubble construction is not optimal for packing 2413

Alexey Kravatskiy

Research led by OpenAI Dot

# The original question

Let $p(2413)$ denote the limiting largest fraction of four-element subsets inducing $2413$ in a permutation of length $n$, as $n\to\infty$. Presutti and Stromquist (Presutti and Stromquist 2010, Conjecture 10.1, p. 316) write: “The measure $\mu_2$ is optimal for 2413 and the packing density of 2413 is $\delta(2413)=0.10473602526603545023\ldots$.” The introductory pages and the 2007 presentation instead give the smaller decimal $0.10472422757673209041\ldots$. Our arguments address both the exact optimality claim and the displayed numbers. Section 11 of (Presutti and Stromquist 2010) discusses adding a third band of recursion boxes but does not establish a positive gain.

Romman (2026) had already resolved both clauses before the date of the present note. The following gives a distinct analytic proof and rational construction; see Related work for the stronger earlier lower bound and further work.

# Isolated boxes and their contribution

For an absolutely continuous $F:[0,1]\to[0,1]$ with $F(0)=0$, $0\le F'\le2$ and $F(t)+1-F(1-t)=2t$, take the symmetric four-segment measure of (Presutti and Stromquist 2010, sec. 6). It assigns measure $dF(t)/4$ to the bottom segment $$B(t)=(1/4+t/2,(1-t)/4)$$ and rotates it through the multiples of $90^\circ$ about the center of the square. In the same left-to-right parameter $t$, the top segment is $T(t)=(1/4+t/2,1-t/4)$ with measure $d(2t-F(t))/4$. The packing rate of this measure, given in (Presutti and Stromquist 2010, Theorem 7.2, Eq. (55)), is $$\begin{aligned}
 \Phi(F)&=\frac3{32}+3J^2+
 \int_0^{1/2}\Big((3t-\tfrac34)F(t)+(\tfrac32t-\tfrac94)F(t)^2-\tfrac12 F(t)^3\Big)\,dt,
 & J&=\int_0^{1/2}F(t)\,dt. \label{phi}
\end{aligned}$$ In particular, $\Phi$ is Lipschitz in $L^1([0,1/2])$ over these distributions: the integral has a uniformly bounded derivative in $F\in[0,1]$, and $J^2$ is Lipschitz on $[0,1]$.

If $F$ has slope zero or two on a band $I\subseteq[0,1/2]$, the band carries mass $|I|/2$, all on the top or bottom segment, respectively. Place a box around this portion of the segment by taking the product of its horizontal and vertical projection intervals. The horizontal interval contains no mass from the other segment or either side segment. The vertical interval contains no exterior mass, because the selected segment is strictly monotone and the other three segments miss its peripheral vertical range. The four rotated boxes and those from any other disjoint band have disjoint projections on each axis, apart from endpoints: the four orientations use central left, central right, and the two peripheral intervals in the horizontal coordinate, and the same description after a quarter-turn in the vertical coordinate. Within each orientation disjoint bands give disjoint projections by monotonicity. All measures used below have atomless marginals, so endpoints can be ignored.

Two or three samples in the same box would make a nontrivial proper interval of the four-point permutation, impossible for $2413$. With at most one sample per box, changing the distribution inside any box while preserving its mass does not affect the induced order. Four samples in one box cannot give $2413$ before replacement because the original segment is monotone. Thus filling the boxes with rotated, affinely rescaled copies of an atomless-marginal law of packing rate $p_0$ gives packing rate $$\Phi(F)+p_0W,\qquad
 W=\frac14\sum_I |I|^4. \label{bubble}$$ Here $2413$ is invariant under quarter-turns, and each of the four boxes of a band contributes $(|I|/2)^4p_0$. If the copies are recursive, the resulting rate is $\Phi(F)/(1-W)$. In the constructions used here the total box mass is less than one, so the recursive law can be sampled by repeating the first-stage procedure within the chosen box, stopping at the first choice of a point outside its boxes. The number of repetitions is almost surely finite; each terminating component has atomless marginals.

# Strict improvement of the proposed measure



**Theorem 1**. *The two-bubble measure $\mu_2$ of Presutti and Stromquist is not optimal for packing $2413$.*





*Proof.* In their construction $F_0$ is zero on $[0,a]$, increases at slope two on $[a,b]$, and then follows a smooth branch $g$ on $[b,1/2]$, where $0<a<b<1/2$. The branch printed in (Presutti and Stromquist 2010, sec. 10, p. 315) is $$g(t)=t-\tfrac32+\sqrt{(t-\tfrac12)^2+\tfrac32+4J}.$$ It matches $F_0$ at $b$. Its derivative is strictly between zero and two. Choose $\alpha>0$ so that $\alpha\le g'\le2-\alpha$ on a right neighborhood of $b$.

For a small $\varepsilon>0$, extend the slope-two band to $h=b+\varepsilon$. Its new terminal height is $L=F_0(b)+2\varepsilon$. Since $g(h)<L$, keep the new $F_\varepsilon$ at height $L$ until it meets $g$ at $c>h$. Since $g'\ge\alpha$, this occurs by $b+2\varepsilon/\alpha$ for sufficiently small $\varepsilon$. Elsewhere on $[0,1/2]$ keep $F_0$, and extend to $[0,1]$ by the normalization identity. The new distribution is admissible, and its difference from $F_0$ has height at most $2\varepsilon$ and support of length $O(\varepsilon)$. Therefore its background packing rate differs by $O(\varepsilon^2)$.

Fill the boxes of $[0,a]$, $[a,h]$, and optionally the new flat band $[h,c]$, using copies of $\mu_2$. If $p_0$ is the packing rate of $\mu_2$, its defining recursive identity is $p_0=\Phi(F_0)+p_0W_0$, with $W_0=(a^4+(b-a)^4)/4$. Moreover $p_0>0$: before the replacements, one point on each segment, with a right-segment point above the left-segment point and a bottom-segment point to the right of the top-segment point, gives $2413$, and strict versions of both inequalities have positive probability in the region where both segment densities are positive. The new rate minus $p_0$ is at least $$-C\varepsilon^2+\frac{p_0}{4}\big((b-a+\varepsilon)^4-(b-a)^4\big)
 \ge -C\varepsilon^2+p_0(b-a)^3\varepsilon>0$$ when $\varepsilon$ is sufficiently small. The packing density is at least the packing rate of any atomless-marginal law: independent sampling gives a permutation almost surely and its expected four-point density equals the rate at every length at least four. ◻



The argument only needs a final positive-width pure band followed by a branch with derivative bounded away from zero and two; a final flat band is treated by interchanging $F(t)$ and $2t-F(t)$ in the local modification.

# An exact rational lower bound

The literal numerical predictions can also be tested without using the reported parameters of $\mu_2$. Put $a=297/2000$ and $b=149/1000$. Use $F=0$ up to $a$, $F(t)=2(t-a)$ on $[a,b]$, and $$F(t)=2(b-a)+(t-b)+\tfrac38\big((t-\tfrac12)^2-(b-\tfrac12)^2\big)
 \qquad (b\le t\le1/2).$$ Extend by normalization. This is admissible since its last derivative is $1+\tfrac34(t-\tfrac12)\in(0,2)$. Recursively fill the boxes of the first two bands. Polynomial integration in <a href="#phi" data-reference-type="eqref" data-reference="phi">[phi]</a> gives $$J=\frac{204563449}{4000000000},\qquad
 \Phi(F)=\frac{234580380464241151864677}{2240000000000000000000000}.$$ Using $W=(a^4+(b-a)^4)/4=3890413841/32000000000000$, we find $$p(2413)\ \ge\ \frac{\Phi(F)}{1-W}
 =\frac{26064486718249016873853}{248858630114570000000000}
 > 0.1047361.$$ The last comparison is exact: subtracting $1047361/10^7$ gives numerator $4348706401896853$ over the same denominator. This exceeds both displayed predictions irrespective of their discrepancy.

# Related work

The symmetric four-segment family, its density formula and its recursive boxes are due to Presutti and Stromquist (2010), who also proposed enlarging the first bubble in §10 and discussed further bubbles in §11. Romman (2026) [disproved Conjecture 10.1](https://doi.org/10.5281/zenodo.25175489) before the present note, by a corner-stationarity obstruction for the entire two-bubble family and an explicit weighted permutation with packing rate
$\frac{118609967629}{1132462080000}=0.104736370182920385\ldots.$
His proof was merged on 27 November 2026 ([PR 84](https://github.com/aliromman/math/pull/84)) and archived on Zenodo on 14 December 2026. This bound is stronger than our rational witness. The distinct argument here is an explicit enlargement of the last pure band, with its strict first-order gain and second-order background cost. A separate finite-order formalization of this approach also proves a uniform strict gap between the supremum of the source family and the packing density, with a single rational staircase beating every member.

Šliacan and Stromquist (2018) obtained the upper bound $0.104780463544$; Besevic (2026) reported a certified upper bound $0.104776$. Liu (2026, [version 2](https://hexagonmath.org/2612.04793v2), §5.3, Theorem 5.2), dated 22 December 2026, credits Romman's refutation and reports the stronger result $p(2413)=0.1047399550082001179\ldots$, expressed through a variational maximum over paths, with a unique extremal permuton. Its global optimality argument and computational certificates have not been independently checked in this note. Neither the perturbation nor the rational lower bound here identifies the exact packing density.

# AI Usage

An OpenAI research agent identified the historical conjecture and related work, developed the last-band perturbation and proof, and derived the rational witness. The latter uses exact polynomial integrals and rational arithmetic.

# AI Reviewers

A separate OpenAI reasoning pass checked the isolated box decomposition, quarter-turn invariance, reflection, and the positive first-order gain versus quadratic cost. An additional independent OpenAI research pass checked the original equation, profile, conjecture and isolated boxes, and independently recomputed the rational witness using exact integer arithmetic. A separate Lean 4 formalization in the finite order-comparison model proves the refutation and the strict uniform gap for the two-bubble family, as well as an exact rational lower bound; it does not formalize every measure-theoretic step of the present exposition.





Liu, Xizhi. 2026. “Flag Algebras, Codex, and an Expensive Workstation.” Hexagon:2612.04793v2, 22 December 2026, §5.3, Theorem 5.2. <https://hexagonmath.org/2612.04793v2>.

Romman, Ali. 2026. “Disproof of Presutti and Stromquist’s Conjecture 10.1 on the proposed packing-density optimizer for 2413.” 27 November 2026, preprint, archived on Zenodo 14 December 2026. <https://doi.org/10.5281/zenodo.25175489>.

Besevic, Ivan. 2026. “A Pure-Kernel Lean 4.36.0 Proof of $p(2413)\le13097/125000$ via Finite Vertex-Stationarity and Order-7 Permutation Flag Algebras.” <https://hexagonmath.org/2612.01059v1>.





Presutti, Cathleen Battiste, and Walter Stromquist. 2010. “Packing Rates of Measures and a Conjecture for the Packing Density of 2413.” In *Permutation Patterns*, edited by Steve Linton, Nik Ruškuc, and Vincent Vatter, 376:287–316. London Mathematical Society Lecture Note Series. Cambridge University Press. <https://doi.org/10.1017/CBO9780511902499.015>.





Šliacan, Jakub, and Walter Stromquist. 2018. “Improving Bounds on Packing Densities of 4-Point Permutations.” *Discrete Mathematics and Theoretical Computer Science* 19 (2). <https://doi.org/10.23638/DMTCS-19-2-3>.




