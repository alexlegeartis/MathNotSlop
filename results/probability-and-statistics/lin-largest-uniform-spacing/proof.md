# The conjecture

Let $D_1,\ldots,D_n$ be the uniform spacings in left-to-right order, i.e., the gaps between consecutive points of the ordered sample including endpoints $0,1$. Let $u_n$ be the maximal probability of choosing the largest spacing over stopping times for the sequential observations $D_i$. Let $v_n$ be the corresponding value for independent, identically distributed continuous observations with their distribution known to the player. Lin (Lin 2021) found the finite-horizon optimal rule for spacings and wrote:

> *Moreover, we conjecture that the limiting optimal probability is the same as in the full-information best-choice problem.*



**Theorem 1**. *There is an absolute constant $C$ such that for $n\ge2$, $$0\le u_n-v_n\le Cn^{-1/3}\log n .$$ In particular $u_n\to 0.580164\ldots$, the classical full-information best-choice limit.*



We do not assert that the exponent in this comparison is optimal.

# Two simulations that respect the observation order

Use independent $X_1,\ldots,X_n\sim\operatorname{Exp}(1)$ for the full-information problem: a quantile transformation preserves both ranks and the information available at each stage. The spacing vector is uniform on the simplex, with law $\operatorname{Dirichlet}(1,\ldots,1)$. If $G\sim\operatorname{Gamma}(n,1)$ is independent of it, $(G D_i)_{i=1}^n$ has the independent exponential law (by the change of variables to sum and proportions). Thus a player seeing $D_i$ can draw $G$ at the start and run an exponential stopping rule on $G D_i$. The ranks agree exactly. Conditioning on the initial random seed shows that this randomization cannot improve the supremum over deterministic rules, hence $u_n\ge v_n$.

In the other direction, division by $\sum_iX_i$ is *not* an admissible simulation: the total is still unknown. Instead, set $R_0=1$ and define $$D_i=R_{i-1}\big(1-e^{-X_i/(n-i)}\big),\quad R_i=R_{i-1}-D_i
       \quad(1\le i<n), \qquad D_n=R_{n-1}.$$ Each $D_i$ is available by time $i$. The fractions $D_i/R_{i-1}$ are independent with laws $\operatorname{Beta}(1,n-i)$; these are exactly the successive conditional fractions of a uniform simplex point, since given any prefix its remaining coordinates are uniform on the remaining simplex. In this coupling the rankings can change, but the maxima are close enough for our purpose.

# Preservation of the maximum

For $n$ sufficiently large put $m=\lceil n^{2/3}\log n\rceil<n$. Write $k=n-i$ so $k\ge m$ throughout the first $n-m$ observations. We have $$\log\frac{n R_{i-1}}k=
 \left(\log\frac nk-\sum_{h=k+1}^{n-1}\frac1h\right)
 -\sum_{j<i}\frac{X_j-1}{n-j}.$$ The term in parentheses is at most $2/m$ in absolute value by integral comparison. For $|\lambda|\le m/2$ the logarithmic moment generating function of the centered sum is at most $\lambda^2/m$: use $-u-\log(1-u)\le u^2$ for $|u|\le1/2$ and $\sum_{h>m}h^{-2}\le1/m$. Taking $\lambda$ of both signs of order $\sqrt{m\log n}$ and applying the union bound gives, outside a set of probability $O(n^{-3})$, $$\sup_{i\le n-m}\left|\frac{nR_{i-1}}{n-i}-1\right|
 \le C_1\sqrt{\frac{\log n}{m}} .$$ Also $\max_iX_i\le5\log n$ except with probability $n^{-4}$. Since $0\le x-k(1-e^{-x/k})\le x^2/(2k)$, we obtain simultaneously $$\max_{i\le n-m}|nD_i-X_i|
 \le C_2\left(\log n\sqrt{\frac{\log n}{m}}+
                  \frac{(\log n)^2}{m}\right)
 \le C_3 n^{-1/3}\log n=:\delta_n .$$ Either maximum belongs to the last $m$ positions with probability at most $2m/n$, by exchangeability of each vector. The gap between the largest and second-largest $X_i$ has the $\operatorname{Exp}(1)$ law: the $n$ ordered exponential gaps are independent with respective rates $n,n-1,\ldots,1$, by the ordered joint density. Except on a further event of probability $1-e^{-2\delta_n}\le2\delta_n$, the two largest exponential observations are more than $2\delta_n$ apart. Whenever both maxima lie in the prefix and all these bounds hold, their indices coincide. Thus the probability of a disagreement is $O(n^{-1/3}\log n)$.

Any stopping rule for spacings may be run on this simulated spacing history by a player observing $X_i$. Its chance of selecting the largest $D_i$ differs from its chance of selecting the largest $X_i$ by at most the mismatch probability. The latter is at most $v_n$, proving Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.

#### More than one rank.

For each fixed $a$, the ordered labels of the top $a$ observations also agree with probability $1-O_a(n^{-1/3}\log n)$. The probability that either top list meets the suffix is at most $2am/n$; the top $a$ exponential gaps have rates $1,\ldots,a$, so the probability that any is at most $2\delta_n$ is at most $a(a+1)\delta_n$. The same coupling therefore compares any $[0,1]$-valued online reward depending only on the chosen actions and these top labels, with the same available actions in both games.

# Related Work

Pyke (Pyke 1965) surveys the classical distributions and representations of spacings. The independent full-information stopping problem is due to Gilbert and Mosteller (Gilbert and Mosteller 1966); its limiting constant and a limiting optimal stopping model are discussed by Gnedin (Gnedin 1996). Neither the independent problem nor the exponential representation is new here. What the conjecture requires is a comparison that does not reveal future observations.

# AI Usage

OpenAI Dot developed the two sequential simulations, derived the concentration and rank-separation bounds, and drafted the note.

# AI Reviewers

An independent OpenAI Dot review checked the two directions of simulation, the prefix and suffix estimates, the exponential gap law, and the transfer of stopping rules to Lin’s original conjecture.





Gilbert, John P., and Frederick Mosteller. 1966. “Recognizing the Maximum of a Sequence.” *Journal of the American Statistical Association* 61: 35–73. <https://doi.org/10.1080/01621459.1966.10502008>.





Gnedin, Alexander V. 1996. “On the Full Information Best-Choice Problem.” *Journal of Applied Probability* 33: 678–87.





Lin, Yi-Shen. 2021. “Optimal Rules for the Sequential Selection of Uniform Spacings.” *Stochastics* 93 (4): 479–512. <https://doi.org/10.1080/17442508.2020.1755286>.





Pyke, Ronald. 1965. “Spacings.” *Journal of the Royal Statistical Society, Series B* 27: 395–436.




