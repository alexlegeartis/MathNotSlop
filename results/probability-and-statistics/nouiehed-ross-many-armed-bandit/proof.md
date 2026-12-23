# The conjecture

Given the hidden index $i$, arm $i$ pays a Bernoulli reward with parameter $\alpha$ and all other arms pay Bernoulli rewards with parameter $\beta$. Each play gives a fresh draw. An arm is *good* if its parameter is $\max(\alpha,\beta)$. For the rule that always plays an arm with greatest posterior probability of being good, Nouiehed and Ross (Nouiehed and Ross 2018, 318) wrote:

> *we conjecture that it also stochastically maximizes the number of wins.*

Thus the same rule must maximize every tail probability, not merely the mean. We prove the following stronger result. For probability laws $F_0,F_1$ on $\mathbb R$ and bounded Borel $\varphi$, set $$h(s)=\int\varphi(s+y)\,(F_1-F_0)(dy).$$



**Theorem 1**. *Suppose exactly one of $m\ge2$ arms has reward law $F_1$ and the others have law $F_0$, with an arbitrary prior over its identity. If $h\ge0$ on $\mathbb R$, always playing an arm of greatest posterior exceptional probability maximizes $\mathbb E\varphi(s+S_n)$ for every initial amount $s$ and horizon $n$, where $S_n$ is the sum of rewards. If $h\le0$, the least posterior is optimal. Every tie between eligible arms may be broken arbitrarily.*



Each sign condition is necessary for the corresponding assertion uniformly in $s,n$ and priors: take $n=1$ with a known exceptional arm. For the Bernoulli problem use $\varphi(s)=\mathbf1_{\{s\ge k\}}$. The sign of $h$ is that of $\alpha-\beta$ wherever $h$ is nonzero. Hence in either order of the two parameters the optimal choice is the arm most likely to be good.

# A pivotal draw and a two-ended deck

We first assume the laws are equivalent and write $L=dF_1/dF_0$. With all observations drawn under the reference law $F_0$, the unnormalized posterior weights are updated by multiplying just the played coordinate by $L(y)$, for observed reward $y$. Denote the update of coordinate $i$ by $D_i(y)$. Fix a deterministic, nonanticipating policy $\pi$ for the moment; $\mathbb E_i^\pi$ denotes expectation with exceptional arm $i$, and $\mathbb E_0$ denotes the all-$F_0$ reference expectation.

Prepare $n-1$ iid $F_0$ cards. Reveal cards for the first $n-1$ plays, each time from either end as determined by the past and the current action. No card is needed for the $n$th action. Write $T$ for the sum of the entire deck and $$H_i(\pi)=\sum_{t=1}^n \mathbf1_{\{A_t=i\}}
             \prod_{u<t:\,A_u=i}L(Y_u),$$ where $Y_u$ is the card revealed at play $u$.



**Lemma 1**. *For every such reveal rule, $$\mathbb E_i^\pi\varphi(s+S_n)-\mathbb E_0\varphi(s+S_n)
    =\mathbb E_{\mathrm{deck}}\big[h(s+T)H_i(\pi)\big].$$*





*Proof.* Interpolate between using the true model for the first $t$ plays and using $F_0$ thereafter, for $t=0,\ldots,n$. At step $t$ the increment vanishes if $A_t\ne i$. Otherwise the true prefix has reference likelihood $\prod_{u<t:A_u=i}L(Y_u)$ and the pivotal draw has signed law $F_1-F_0$. The suffix consists of $n-t$ fresh ordinary draws. Conditionally on the revealed $t-1$ cards, the unexposed deck supplies exactly this suffix. Integrating out the pivotal draw gives $h$ evaluated at $s$ plus the sum of the prefix and suffix, which is $s+T$ in every term. The prefix likelihood has expectation one under the reference law, so summation is justified. ◻



Let $G$ be the proposed greatest- or least-weight rule, with ties resolved by a fixed label order. Write $jG$ for playing $j$ once and then following $G$.



**Lemma 2**. *For a fixed starting prior and $h\ge0$, $$\mathbb E_i^G\varphi(s+S_n)-\mathbb E_i^{jG}\varphi(s+S_n)
 \begin{cases}\ge0,&i\ne j,\\ \le0,&i=j.\end{cases}$$ For $h\le0$ both inequalities reverse.*





*Proof.* Apply Lemma <a href="#lem:deck" data-reference-type="ref" data-reference="lem:deck">1</a> on the same deck to both policies. Each reads from the right for $j$ and from the left for any other arm. The right-hand sequence of $j$-observations is fixed. The sequence of non-$j$ plays is autonomous: among these arms each policy always chooses the best current weight in the same fixed label order, and $j$-plays do not change any of these weights. The identity of the $r$th non-$j$ play therefore depends only on the first $r-1$ left cards.

After one play, $jG$ has used $j$ at least as often as $G$. When the two counts coincide at any later time, both runs have used identical left and right prefixes; all weights coincide and both continue identically. Since the count difference can change by at most one per play, it never becomes negative. At time $n$, $G$ has used a longer or equal prefix of the same non-$j$ sequence and a shorter or equal prefix of the same $j$ sequence. Hence $H_i(G)\ge H_i(jG)$ for $i\ne j$ and the reverse holds for $i=j$: each is a sum of nonnegative contributions from its own successive pulls. The final pull needs no subsequent observation. Multiplying by the common fixed-sign factor $h(s+T)$ proves the lemma. This argument compares occupations, not the realized numbers of wins on the two paths. ◻



# Why the one-step comparisons imply optimality

For unnormalized weights $x=(x_1,\ldots,x_m)\ge0$, let $V_n(x,s)=\sup_\pi \sum_i x_i\mathbb E_i^\pi\varphi(s+S_n)$. Let $Q_{i,n}$ be the same value with first arm fixed to $i$. With $V_0=(\sum_i x_i)\varphi(s)$ the recursion is $$Q_{i,n}=U_iV_{n-1},\quad V_n=\max_i Q_{i,n},\qquad
 (U_iW)(x,s)=\int W(D_i(y)x,s+y)\,F_0(dy).$$ The two fixed-play operators $U_i,U_j$ commute by Fubini: their coordinate multiplications and reward additions commute. For fixed $s$, both unrestricted and restricted values are convex Lipschitz functions of $x$, being suprema of linear payoffs with uniformly bounded coefficients. Randomizing cannot improve these finite-action optima.



*Proof of Theorem <a href="#thm:main" data-reference-type="ref" data-reference="thm:main">1</a>.* The one-step formula is $Q_{i,1}=(\sum_\ell x_\ell)\int\varphi(s+y)F_0(dy)+x_i h(s)$. Inductively suppose $G$ is optimal through horizon $n-1$ for every state. At horizon $n-1$ the forced-play regret is $R_j=V_{n-1}-Q_{j,n-1}$. On a coordinate line in $x_i$, both terms are differentiable almost everywhere. At such a point, fix the two policies $G$ and $jG$ associated with this prior. By induction they attain, respectively, the unrestricted and restricted values there. Each fixed policy’s linear payoff supports the corresponding convex value, so its slope equals the derivative on the line. In particular $$\partial_i R_j
   = \mathbb E_i^G\varphi(s+S_{n-1})-
     \mathbb E_i^{jG}\varphi(s+S_{n-1}).$$ By Lemma <a href="#lem:sign" data-reference-type="ref" data-reference="lem:sign">2</a> and absolute continuity on lines, if $h\ge0$ then $R_j$ is nondecreasing in every other weight and nonincreasing in its own, for every $s$. For $h\le0$ the directions reverse.

For $i\ne j$ commutation cancels the common two-fixed-pull term: $$Q_{i,n}-Q_{j,n}=U_iR_j-U_jR_i.$$ If $h\ge0$, the right side is nondecreasing in $x_i$ since the diagonal updates have nonnegative multipliers. At $x_i=x_j$ the left side is zero by label symmetry. Hence $x_i\ge x_j$ implies $Q_{i,n}\ge Q_{j,n}$. For $h\le0$ the inequalities reverse in the required way. This proves the induction, including ties.

Finally replace $F_1,F_0$ by $(1-\varepsilon)F_1+\varepsilon F_0$ and $(1-\varepsilon)F_0+\varepsilon F_1$, respectively, for $0<\varepsilon<1/2$. These laws are equivalent and their gap is $(1-2\varepsilon)h$. For every fixed policy and true index, couple its observations to the original experiment until a contamination coin fires. The probability of a discrepancy is at most $n\varepsilon$, uniformly in the policy. All restricted first-action values therefore converge to their original values. Their ordering by the *initial* weights survives the limit at every state and horizon. Applying that optimal first-action rule successively gives the claimed policy for the original laws, including singular and deterministic ones. ◻



# Related work

Feldman (Feldman 1962) and Rodman (Rodman 1978) established earlier expected-reward results. Nouiehed and Ross (Nouiehed and Ross 2018) proved the extreme thresholds $k=1,n$ and the two-arm case $k=n-1$. Chen, Lin and Zhang (Chen, Lin, and Zhang 2024) established full stochastic optimality for two arms, as well as a general utility criterion there. Our fixed-action commutation and monotonicity argument is related to theirs. The common pivotal deck and the autonomous subsequence on deleting one arm establish the signs for every other arm separately. This is the step needed for the arbitrary finite-arm claim.

# AI Usage

OpenAI Dot developed the pivotal-deck identity, two-ended coupling and coordinate-monotonicity proof, checked the scope against the two-arm literature, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact original question and the two-arm precedent, the shared-deck likelihood calculation, the terminal no-reveal case, the coordinate supporting-line argument, commutation, and the approximation for singular reward laws. No human or proof-assistant verification is claimed.





Chen, Zengjing, Yiwei Lin, and Jichen Zhang. 2024. “A Confirmation of a Conjecture on Feldman’s Two-Armed Bandit Problem.” *Journal of Applied Probability* 61 (1): 121–36. <https://doi.org/10.1017/jpr.2023.24>.





Feldman, Dorian. 1962. “Contributions to the Two-Armed Bandit Problem.” *Annals of Mathematical Statistics* 33: 847–56.





Nouiehed, Maher, and Sheldon M. Ross. 2018. “A Conjecture on the Feldman Bandit Problem.” *Journal of Applied Probability* 55 (1): 318–24. <https://doi.org/10.1017/jpr.2018.19>.





Rodman, Leiba. 1978. “On the Many-Armed Bandit Problem.” *Annals of Probability* 6 (3): 491–98. <https://doi.org/10.1214/aop/1176995533>.




