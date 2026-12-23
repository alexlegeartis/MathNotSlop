# Original question

Start with the edge $1$–$2$ rooted at $1$. When a vertex is added, its parent is chosen with probability proportional to the parent’s degree plus $\alpha$, for fixed $\alpha>-1$. Let $W_i(T_N)$ count the vertices at depth $i$ when the tree has $N$ vertices. Berzunza, Cai and Holmgren (Berzunza, Cai, and Holmgren 2021, sec. 4.3.4, preprint p. 26; journal p. 27) ask whether

> an estimation similar to (38) holds for all $\alpha>-1$.

The estimate in their (38) specifies the expected profile uniformly up to every fixed multiple of $\log N$, with a relative $O(1/\log N)$ error. Here $N=n+1$ in the indexing of their growth rule. We do not address their separate conjecture on nondegenerate fluctuations in Remark 22.



**Theorem 1**. *Write $\delta=1/(2+\alpha)$, $\beta=1-\delta$, $L=\beta\log N$, and $\rho=(i-1)/L$. For every fixed $R>0$, uniformly for integers $1\le i\le R\log N$, $$\begin{aligned}
 \mathbb E W_i(T_N)
 &=
 \frac{N^\delta L^{i-1}}{(i-1)!}
 \frac{(1+\rho)\Gamma(2-2\delta)}
      {(1+(1+\alpha)\rho)\Gamma(2-\delta+\beta\rho)}
 \left(1+O_{\alpha,R}((\log N)^{-1})\right).
\end{aligned}$$ For every fixed integer $k\ge1$, the $k$-cut number then satisfies $$\frac{(\beta\log N)^{1/k}}{N}K(T_N)
 \ \xrightarrow{\Pr}\ (k!)^{1/k}\Gamma(1+1/k).$$*



# Weighted profile and the negative pole

Define $A_N(z)=\mathbb E\sum_v(\deg(v)+\alpha)z^{d(v)}$ and $F_N(z)=\mathbb E\sum_v z^{d(v)}$, where $d(v)$ is depth. A birth from depth $j$ contributes $z^j+(1+\alpha)z^{j+1}$ to the weighted profile. The total attachment weight is $(2+\alpha)(N-2\delta)$. Multiplying the resulting one-step factors from the initial edge gives Katona’s formula (Katona 2005, Lemmas 1–2), $$A_N(z)=(1+\alpha)(1+z)
 \frac{\Gamma(N-\delta+\beta z)\Gamma(2-2\delta)}
      {\Gamma(N-2\delta)\Gamma(2-\delta+\beta z)}.$$ The right-hand side is a finite product. Counting each child at its parent’s depth gives $$A_N(z)=(1+\alpha)F_N(z)-1+\frac{F_N(z)-1}{z},
 \qquad
 \frac{F_N(z)-1}{z}=\frac{A_N(z)-\alpha}{1+(1+\alpha)z}.$$ Put $s=1/(1+\alpha)=\delta/\beta$. At $z=-s$ all one-step factors of $A_N$ equal 1 and $A_N(-s)=\alpha$. The quotient is entire, but taking only the leading Gamma term in the numerator would lose this cancellation.

Define the entire function $$a(z)=\frac{(1+\alpha)(1+z)\Gamma(2-2\delta)}
                 {\Gamma(2-\delta+\beta z)} .$$ Then $a(-s)=\alpha$, and $E_N(z):=A_N(z)-N^\delta e^{Lz}a(z)$ is $O(N^{\delta+\beta\Re z-1})$ uniformly on fixed compact disks by the Gamma-ratio estimate. In particular $E_N(-s)=0$. With the entire $\chi(z)=(a(z)-a(-s))/(z+s)$, we have $$\begin{aligned}
 \frac{F_N(z)-1}{z}
 &=\frac{N^\delta}{1+\alpha}
 \left(e^{Lz}\chi(z)+\alpha\,\frac{e^{Lz}-e^{-Ls}}{z+s}\right)
   +\frac{E_N(z)}{(1+\alpha)(z+s)}. \label{eq:split}
\end{aligned}$$

# Uniform extraction from the first level

Set $j=i-1$ and $\rho=j/L$. Cauchy’s derivative estimate at radius $1/\log N$ bounds $|E_N'(w)|$ by $C(\log N)N^{\delta+\beta\Re w-1}$ on a fixed disk. Integrate along the segment from $-s$ to $z$ to bound the last quotient in <a href="#eq:split" data-reference-type="eqref" data-reference="eq:split">[eq:split]</a> on $|z|\le\rho$ by $C(\log N)N^{\delta+\beta\rho-1}$. Cauchy’s coefficient bound at $\rho$ and Stirling’s formula show that its $j$-th coefficient, normalized by $N^\delta L^j/j!$, is $O(\log N\sqrt{j+1}/N)$; for $j=0$ evaluate at $z=0$.

For an entire $\chi(z)=\sum_m\chi_m z^m$, the $j$-th coefficient of $e^{Lz}\chi(z)$, divided by $L^j/j!$, is $\sum_m\chi_m(j)_m/L^m$, where the falling factorial vanishes for $m>j$. For $j\ge1$ and $m\ge2$, $$0\le\rho^m-(j)_m/L^m
 \le \frac{m(m-1)}{2L}\rho^{m-1}.$$ For $m\le j$ this follows by telescoping the products. For $m>j$, the upper bound follows from $j\le m(m-1)/2$. The terms $m=0,1$ are exact, and so is the $j=0$ case. Absolute convergence on a larger disk proves that the normalized coefficient is $\chi(\rho)+O(L^{-1})$, uniformly for bounded nonnegative $\rho$.

The $j$-th coefficient of the other leading term is obtained from $$\frac{e^{Lz}-e^{-Ls}}{z+s}=\int_0^L e^{-s(L-v)}e^{vz}\,dv.$$ After the same normalization it equals $\int_0^L e^{-su}(1-u/L)^j\,du$. This differs from $1/(s+\rho)$ by $O(L^{-1})$: on $u\le L/2$ use $0\le e^{-\rho u}-(1-u/L)^j\le C e^{-\rho u}j u^2/L^2$, and the remaining tails against $e^{-su}$ are exponentially small. Combining the leading coefficients gives $\chi(\rho)+\alpha/(s+\rho)=a(\rho)/(s+\rho)$. This quantity is positive and bounded below on every fixed nonnegative compact interval. Substituting it into <a href="#eq:split" data-reference-type="eqref" data-reference="eq:split">[eq:split]</a> proves the uniform relative error.

# Application to the first-order cut limit

For fixed positive $z$, the exact transform gives $F_N(z)\sim c(z)N^{\delta+\beta z}$, with $c(z)>0$. Chernoff bounds near $z=1$ give $D/(\beta\log N)\to1$ in probability for the depth $D$ of a uniform vertex. A fixed $z>1$ similarly bounds the tree height by $O_{\Pr}(\log N)$. At $z=1/2$ the same bound gives $$\Pr(D\le\varepsilon \log N)
 \le C N^{-\beta/2+\varepsilon\log 2}.$$ This is polynomially small for sufficiently small $\varepsilon>0$.

For a vertex of birth label $j\ge3$, write $S$ for the size of its subtree at size $N$. The subtree attachment weight is $(2+\alpha)S-1$, so $S$ increments by one with probability $(S-\delta)/(N-2\delta)$. The ratio $$\frac{(S-\delta)(S-\delta+1)}
      {(N-2\delta)(N-2\delta+1)}$$ is a bounded martingale, as numerator and denominator have the same one-step expected multiplicative factor. At birth $S=1$, and $S-\delta\ge(1-\delta)S$. Therefore two independent uniform vertices both lie in this subtree with probability $O_\alpha(j^{-2})$. Summing over labels $j\ge M$ proves that the birth label, and thus depth, of their last common ancestor is tight.

For fixed many samples the joint overlaps of root paths are thus tight, and the number of new edges contributed by each path, divided by $\beta\log N$, tends to 1. In (Berzunza, Cai, and Holmgren 2021, Theorem 16) take $a_N=(\beta\log N)^{-1}$. For its inverse-product hypothesis, denote by $L_i$ the number of edges in the union of the first $i$ paths. On nonroot samples, $L_i\ge D_i\ge1$, so the normalized inverse product $(a_N^q L_1\cdots L_q)^{-1/k}$ is bounded by $(\beta\log N)^{q/k}$. The event that any sample has depth at most $\varepsilon\log N$ contributes $o(1)$ by the preceding polynomial bound. On the complement the product is uniformly bounded and converges in probability to $(q!)^{-1/k}$. This verifies the hypotheses. The moment integral for the normalized first-record count $K_1$ is $q!$ times the integral of $\prod_i e^{-x_i^k/k!}$ on the ordered positive cone, so it is the $q$-th power of $(k!)^{1/k}\Gamma(1+1/k)$.

For the total count, the probability of an $r$-record at depth $d\ge1$ is at most $C_{k,r}d^{-r/k}$. Indeed, integrate the Gamma$(r,1)$ density against the $d$-th power of the Gamma$(k,1)$ upper tail; up to time 1 that power is at most $e^{-cdx^k}$, and after time 1 it is exponentially small in $d$. With the small-depth bound this gives $\mathbb E K_r=O(N(\log N)^{-r/k})$. The root contributes at most one record of each type. Since $K$ has the law of $\sum_{r=1}^k K_r$, the higher types vanish in the claimed normalization.

# Related Work

Katona (Katona 2005) already gives the exact degree-weighted transform and its Gamma estimate; in conjunction with (Berzunza, Cai, and Holmgren 2021, Theorem 16), its elementary profile bound suffices for the first-order cut application. Kabluchko, Marynych and Sulzbach (Kabluchko, Marynych, and Sulzbach 2017, Theorem 3.16) give general mean-profile expansions under positive tilting on compact tilt intervals. The explicit estimate here is for the unweighted profile of the stated edge seed and includes depth one and all vanishing tilts. Hwang’s plane-oriented recursive-tree estimate (Hwang 2007) uses root weight $1+\text{outdegree}$ at $\alpha=0$, unlike the unplanted root in the specified edge seed. In particular the edge seed gives $\mathbb E W_1\sim 2\sqrt{N}/\sqrt\pi$, whereas Hwang’s seed gives $\sqrt{\pi N}$. The cut limit does not depend on this distinction.

# AI Usage

OpenAI Dot developed the removable-pole decomposition and uniform coefficient extraction, checked the edge-seed normalization, and derived the cut application.

# AI Reviewers

A separate OpenAI Dot review verified the exact original question, the profile extraction through depth one, the subtree-urn overlap bound, and the cut-limit moment argument.





Berzunza, Gabriel, Xing Shi Cai, and Cecilia Holmgren. 2021. “The $k$-Cut Model in Deterministic and Random Trees.” *Electronic Journal of Combinatorics* 28 (1): P1.25. <https://doi.org/10.37236/9486>.





Hwang, Hsien-Kuei. 2007. “Profiles of Random Trees: Plane-Oriented Recursive Trees.” *Random Structures & Algorithms* 30 (3): 380–413. <https://doi.org/10.1002/rsa.20139>.





Kabluchko, Zakhar, Alexander Marynych, and Henning Sulzbach. 2017. “General Edgeworth Expansions with Applications to Profiles of Random Trees.” *Annals of Applied Probability* 27 (6): 3478–3524. <https://doi.org/10.1214/17-AAP1285>.





Katona, Zsolt. 2005. “Width of a Scale-Free Tree.” *Journal of Applied Probability* 42 (3): 839–50. <https://doi.org/10.1239/jap/1127322031>.




