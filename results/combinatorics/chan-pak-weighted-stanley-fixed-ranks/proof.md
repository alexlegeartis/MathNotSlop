# Original question

Chan and Pak (Chan and Pak 2025, sec. 9.5, p. 23) ask in Open Problem 9.8:

> Find a weighted version of Theorem 9.7, i.e. a common generalization of Theorems 9.4 and 9.7. *Chan and Pak (2023), [Open Problem 9.8](https://arxiv.org/pdf/2311.02743v1#page=23).*

The cited Theorem 9.4 is the multivariate $q$-Stanley inequality for width two. Their Theorem 9.6 is the positive, order-reversingly weighted Stanley inequality for arbitrary posets without rank prescriptions. We give both corresponding extensions. Throughout, the middle rank in a log-concavity comparison is not one of the prescribed ranks. This is the slot-wise comparison of Stanley’s mixed-volume theorem (Stanley 1981, Theorems 3.1–3.2); the survey display (9.6), read at an occupied middle rank, is false.

The same authors previously asked whether their weighted Stanley inequality can be derived from Alexandrov–Fenchel (Chan and Pak 2024, sec. 17.11, p. 67 of arXiv v1). Taking no rank prescriptions in the proof below answers that question affirmatively. We do not address their separate question about recovering the weighted equality conditions by geometric methods.



**Theorem 1**. *Let $P$ be a finite poset, with ranks $c_j$ prescribed for distinct elements $z_j$, and let $x$ be distinct from all $z_j$. Give the elements weights $\omega_i>0$ with $\omega_i\ge\omega_j$ whenever $i\prec j$. Define $$N_\omega(a)=\sum_{\substack{f\text{ a linear extension}\\
f(z_j)=c_j\ \forall j,\quad f(x)=a}}\ \prod_{f(i)<a}\omega_i.$$ At every unoccupied middle rank $a$, $N_\omega(a)^2\ge N_\omega(a-1)N_\omega(a+1)$.*





*Proof.* It suffices to consider positive right-hand side. Then all three ranks lie in the same slot among the prescribed ranks. In particular the order of the marked elements $z_j$ and $x$ is fixed and is consistent with $P$.

Take a vector $s=(s_0,\dots,s_m)$ of nonnegative lengths, where $m$ is the number of marked elements. Place the marks at successive internal cumulative sums in $[0,S]$, $S=\sum_h s_h$; let $t$ be the coordinate of $x$. Start with the order-preserving vectors $u_i\in[0,S]$ respecting these marks. On the coordinates, use the increasing maps $$F_i(u)=
\begin{cases}
\omega_i u,&u\le t,\\
u+(\omega_i-1)t,&u\ge t.
\end{cases}$$ Write $Y(s)$ for the image on the $d=|P|-m$ unmarked coordinates, substituting the prescribed images for the marked coordinates. For $i\prec j$ the transformed order is exactly $$y_i\le \frac{\omega_i}{\omega_j}y_j,
\qquad y_i\le y_j+(\omega_i-\omega_j)t .$$ Indeed $F_i\circ F_j^{-1}$ is the minimum of these two affine functions, which agree at $y_j=\omega_jt$. The other constraints are $0\le y_i\le S+(\omega_i-1)t$ and the marked coordinate equations, also linear in $s$. Thus $Y(s)$ is a convex polytope, and $Y(s)+Y(s')\subseteq Y(s+s')$ by addition of these constraints.

In fact $Y(s)=\sum_h s_hK_h$ with $K_h=Y(e_h)$. One inclusion follows by addition and scaling. For the other, decompose any original coordinate into its portions in the successive intervals: the portion in interval $h$ is $\min(s_h,\max(0,u_i-b_h))$, where $b_h=\sum_{g<h}s_g$. Each vector of portions is order-preserving and respects the collapsed marked coordinates for $s_he_h$. Under the map for this axis vector, its coordinates scale by $\omega_i$ if the interval is before $x$, and by $1$ otherwise. Summing these images recovers $F_i(u_i)$. This proves the claimed decomposition, including zero lengths.

For positive lengths the strict linear-extension regions partition the slice up to a null set. If an extension has $\alpha_h$ unmarked elements in interval $h$, its region has volume $\prod_h s_h^{\alpha_h}/\alpha_h!$ before the transformation, and the coordinate Jacobian multiplies this by the product of the unmarked weights before $x$. The product $W$ of the marked weights before $x$ is fixed. With $N_\alpha$ denoting the full weighted count for this gap vector, comparison to the mixed-volume polynomial gives $$\frac{N_\alpha}{W}=d!\,V(K_0[\alpha_0],\ldots,K_m[\alpha_m]).$$ Here $K_h[\alpha_h]$ means $\alpha_h$ copies of $K_h$, and $V(K[d])=\operatorname{vol}_d(K)$. Moving $x$ one rank changes only the two gap counts flanking it, in opposite directions. Both flanking central counts are positive when both neighboring counts are positive. Apply Alexandrov–Fenchel with one copy of each flanking body and the other $d-2$ copies fixed. This proves the theorem; lower-dimensional bodies are allowed by continuity. ◻



#### The coefficientwise width-two version.

Partition the poset into chains $(u_i)$ and $(v_j)$, with $x$ in the first chain. For an extension $f$, use the weight $\prod_i q_i^{f(u_i)}$. Prescribing $f(u_i)=c$ amounts to adjoining $v_{c-i}\prec u_i\prec v_{c-i+1}$, with the absent boundary comparison omitted, because $c-i$ is exactly the number of second-chain elements before $u_i$. The symmetric rule prescribes ranks of second-chain elements. Out-of-range requirements or cycles mean no extensions; otherwise the augmented poset has the same two chains and exactly the required extensions. The multivariate $q$-Stanley inequality of Chan, Pak and Panova (Chan and Pak 2025, Theorem 9.4) (equivalently (Chan, Pak, and Panova 2023, Theorem 7.1), by passing from rank differences to ranks) applied to it proves the claimed coefficientwise extension. Width one is immediate from the unique extension. Both weights can be used together: at a fixed rank of $x=u_k$, the numerical predecessor weight is constant on the family, and its successive ratios are the nonincreasing weights of the second chain. Multiplying by these numerical factors preserves the coefficientwise inequality.

# Related Work

A three-element antichain with one element pinned to rank two gives counts $(1,0,1)$ for a different element, so the occupied middle rank must be excluded. Simply deleting occupied ranks does not give a log-concave sequence in general: if the only relation on $\{x,z,y,w\}$ is $z\prec y$ and $z$ is pinned to rank two, the counts in the other ranks are $(2,1,1)$. When all weights equal one, the theorem recovers Stanley’s slot-wise inequality; with no rank prescriptions it recovers Chan and Pak’s weighted theorem (Chan and Pak 2024, Theorem 1.35). Virtanen’s inclusion coupling (Virtanen 2026) answers a different rank inequality with no fixed ranks.

# AI Usage

An OpenAI research agent derived the coordinate change, the clamping argument, and the mixed-volume proof, then checked the rank domain against the original statements.

# AI Reviewers

Two separate OpenAI reviewers checked the Minkowski decomposition, coefficient normalization, comparison of neighboring ranks, and the scope of the original question.





Chan, Swee Hong, and Igor Pak. 2024. “Log-Concave Poset Inequalities.” *Journal of Association for Mathematical Research* 2: 53–153.





———. 2025. “Linear Extensions of Finite Posets.” *EMS Surveys in Mathematical Sciences*. <https://doi.org/10.4171/EMSS/97>.





Chan, Swee Hong, Igor Pak, and Greta Panova. 2023. “Extensions of the Kahn–Saks Inequality for Posets of Width Two.” *Combinatorial Theory* 3 (1).





Stanley, Richard P. 1981. “Two Combinatorial Applications of the Aleksandrov–Fenchel Inequalities.” *Journal of Combinatorial Theory, Series A* 31: 56–65. <https://doi.org/10.1016/0097-3165(81)90053-4>.





Virtanen, Jukka T. 2026. “An Inclusion Coupling of Prefix Laws and the Chan–Pak Rank Inequality for All Finite Posets.”




