# Original questions

Elizalde (Elizalde 2004, sec. 3.1 and 7; preprint pp. 6 and 29) asked to *find a generating function for fixed points and excedances in $123$-avoiding permutations*. Krityakierne, Thanatipanonda, and Zeilberger (Krityakierne, Thanatipanonda, and Zeilberger 2026, sec. 2.6, Open Problem 1) asked for an efficient method to compute the double-deficiency counting polynomials for the same class. For $\pi\in\operatorname{Av}_n(123)$, let $\mathrm{fp}$ count $\pi(i)=i$, let $\mathrm{exc}$ count $\pi(i)>i$, and let $\mathrm{dd}$ count $\pi(i)<i<\pi^{-1}(i)$. Define $$F(x,q,y,z)=\sum_{n\ge0}z^n
  \sum_{\pi\in\operatorname{Av}_n(123)}x^{\mathrm{fp}(\pi)}q^{\mathrm{exc}(\pi)}y^{\mathrm{dd}(\pi)}.$$



**Theorem 1**. *Let $C(t)=(1-\sqrt{1-4t})/(2t)$ and $B(t,s)=C(t)/(1-tsC(t)^2)$. With the explicit four-state rational series $D$ below, $$F(x,q,y,z)=\operatorname{CT}_{a,b,v,w}\!
  \left[B\!\left(zw,\frac{v}{ab}\right)
  B\!\left(\frac{qz}{w},\frac1{abv}\right)D\right].$$ The right side is expanded in $z$ before taking constant terms. It is $D$-finite in $z$ over $\mathbb Q(x,q,y)$. All joint coefficient tables through size $N$ can be computed in $O(N^6)$ integer arithmetic operations.*



# The four-state series

The letters in a column pair $(R,C)$ belong to $\{A,B\}$. Each occurrence has a tag $E,L$, or $F$ (early, late, fixed). Equal letters have equal tags; a fixed tag is allowed only on a pair of equal letters. The state is a subset of $\{A,B\}$, initially empty. A tag $E$ requires its letter absent from the state and leaves the state unchanged. A fixed pair requires its letter absent and inserts it; $L$ inserts its letter regardless of the previous state. These rules apply to the tags in a column simultaneously. All terminal states are allowed.

A column gives factor $zv^{[R=A]-[C=A]}$, and also $x$ for a fixed pair, $q$ for a row tagged $E$, and $y$ for row $L$ and column $E$. Each $A$ tagged $E$ or $L$ contributes $a^{-1}$ or $a$, respectively. Each $B$ tagged $E$ or $L$ contributes $b$ or $b^{-1}$, respectively. An $F$ gives no $a,b$ factor.

Let $M$ be the $4$-by-$4$ transition matrix summing these weighted columns. Let $P$ keep only columns with an $A$ tagged $L$ or $F$; let $Q$ keep only columns with a $B$ tagged $E$ or $F$; let $S$ discard the $BB$ columns. With $\mathbf e$ selecting the empty initial state and $\mathbf 1$ the all-ones vector, set $$D=1+\mathbf e S\mathbf1
   +\mathbf e\big[P(I-M)^{-1}M+(M-P)(I-M)^{-1}Q\big]\mathbf1 .$$ Thus a word of length at least two must start with a $P$-column or end with a $Q$-column. The two terms count these alternatives without overlap.

# Two words and a path

An entry of a $123$-avoider is colored $A$ if it is the left endpoint of an increasing pair or belongs to no increasing pair. Otherwise it is colored $B$. No entry can be both a left and a right endpoint. Both colors give decreasing subsequences. Let $R_i$ be the color of position $i$ and $C_i$ the color of value $i$. Two such words with common totals $k_X$ for $X\in\{A,B\}$ reconstruct a permutation by matching each color’s positions and values in opposite order. It avoids $123$, although the chosen coloring must still be checked.

Use $R_X(i)$ and $C_X(i)$ for prefix counts, and put $$h(i)=R_A(i)+C_A(n-i)-k_A,\qquad T_X(i)=R_X(i)+C_X(i).$$ The words have the stated canonical coloring exactly when $h\ge0$ and a $BB$ flat step at height zero is forbidden. Here the step at $i$ is $(R_i,C_{n+1-i})$: $AB$ raises height, $BA$ lowers it, and equal letters give flat steps. To see the characterization, complement the values so that same-colored entries are matched in increasing order and increasing pairs become inversions. At a cut, $h$ is the number of forward $A$-crossings minus backward $A$-crossings. For a given color both directions cannot occur, and total forward and backward crossings are equal. A forward and a backward crossing form an inversion whose left entry is forward. Hence the canonical colors give $h>0$ at crossing cuts and $h=0$ at all other cuts. Conversely $h\ge0$ rules out forward $B$-crossings and backward $A$-crossings. If an inversion $i<j$ had left $B$ and right $A$, the left entry would cross forward if its complemented value exceeded $i$; otherwise the right entry would cross backward. Finally, an isolated entry has uncrossed cuts on both sides, so is colored $A$ precisely by the flat-step rule.

If $R_i=X$, then $\pi(i)>i$ exactly when $T_X(i)\le k_X$. Equality holds precisely when $C_i=X$ and $T_X(i)=k_X+1$. This follows because row number $s$ of color $X$ matches the column with ascending rank $k_X+1-s$ in that color. The equal-color fixed pair jumps from $k_X-1$ to $k_X+1$. Switching row and column gives the same comparison for $\pi^{-1}$. Tagging occurrences before and after the midpoint as $E,L$, and the jump across it as $F$, therefore records exactly the statistics in Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>. In particular a double deficiency has row $L$, column $E$.

# Folding and the three balances

Write $\sigma_X(i)=T_X(n-i)-T_X(i)$ and $K_i=h(i)+h(n-i)$. As $K_i=T_A(i)+T_A(n-i)-2k_A$, we have $$\begin{array}{ll}
 T_A(i)-k_A=(K_i-\sigma_A(i))/2,&
 T_A(n-i)-k_A=(K_i+\sigma_A(i))/2,\\
 T_B(i)-k_B=(-K_i-\sigma_B(i))/2,&
 T_B(n-i)-k_B=(-K_i+\sigma_B(i))/2.
\end{array}$$ Let $r$ be the last $i\le\lfloor n/2\rfloor$ with $T_A(i)\le k_A$ and $T_B(n-i)\ge k_B$. These indices form an initial segment containing zero. At $r$, since $K_r\ge0$, both colors are at or below their midpoint on the left and at or above it on the right. All columns up to $r$ are tagged early, and all strictly after $n-r$ late; together they contribute $q^r$ and no fixed point or double deficiency.

At an inner cut $r<i\le\lfloor n/2\rfloor$, either $T_A(i)>k_A$ or $T_B(n-i)<k_B$. In the first case $h(i),h(n-i)\ge T_A(i)-k_A>0$ by monotonicity of the prefix counts. In the second use $h(j)=k_B-R_B(j)-C_B(n-j)$ to get both heights at least $k_B-T_B(n-i)>0$. Thus every interior height of the central segment is positive. If its length is at least two, the last-cut property is exactly that its first column has an $A$ tagged $L$ or $F$, or its last column a $B$ tagged $E$ or $F$. These are the two failed midpoint tests at $r+1$. If its length is one, $BB$ is forbidden: the cut test forces $K_r=0$ for a $BB$ middle column, making it a forbidden flat at zero.

The outside pieces are the paths from the two ends of $h$ to heights $H=h(r)$ and $J=h(n-r)$, both of length $r$. The right path is read with column and row interchanged. Replacing $AB,BA,AA,BB$ by $uu,dd,ud,du$ gives nonnegative simple path prefixes of length $2r$ ending at $2H$ and $2J$. The number with endpoint $2H$ is $\binom{2r}{r-H}-\binom{2r}{r-H-1}=[t^{r-H}]C(t)^{2H+1}$. The coefficient formula splits the prefix at its $2H$ unmatched up steps. Hence $B(t,s)$ counts one outside piece by length and endpoint.

For the converse construction take two outside pieces and a central word counted by $D$. Put $K=H+J$ and let $E_X,L_X,F_X$ be the central counts of early and late occurrences and of fixed pairs of color $X$. Row and column totals for $A$ agree precisely when the central $v$-exponent is $J-H$, because the two outer contributions to the row-minus-column difference are $H$ and $-J$. The other two balances are $$L_A-E_A=K,\qquad E_B-L_B=K.$$ Indeed $\sigma_X(r)=E_X+L_X+2F_X$, and the deficits $k_X-T_X(r)$ must be $E_X+F_X$. By the displayed prefix identities these are exactly the two balances. Conversely they ensure that the tags agree with the true thresholds. They also ensure the cut test at $r$. If the center has length at least two, its endpoint tag condition makes the test fail at $r+1$, hence at every subsequent inner cut, so the positivity argument certifies all interior heights; it uses only the threshold inequalities, not already-proved canonicity. For length zero or one the endpoint heights and the single-column rule suffice. The canonical path rule is now valid everywhere.

This is a bijection. The $w$-constant term makes the outside lengths equal, the $v$-term imposes the row/column balance, and the $a,b$-terms impose the midpoint balances. The factors $z^{2r}q^r$ and the central weights then give the claimed formula.

# Coefficient extraction

For each central length, the transfer keeps the coefficients in $a,b,v,q,x,y$. The $x$-degree is at most two and the other five index ranges have length $O(N)$. Multiplication by a transition shifts indices by bounded amounts. Keeping the first and last column conditions takes only a bounded number of flags, so computing all central tables through $N$ costs $O(N^6)$ arithmetic operations. For each size $n$, there are $O(n^3)$ choices of $r,H,J$; at the prescribed three balance indices the central tables contribute $O(n^2)$ possible degrees in $q,y$. Summing over $n\le N$ gives the same bound. The integers have $O(N)$ bits, since the total number of tagged columns at length $N$ is at most exponential. Specialize $x=q=1$ for the double-deficiency polynomials.

To see $D$-finiteness, the auxiliary Laurent exponents in degree $n$ of the product in Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a> are between $-2n$ and $2n$. Substitute $z(abvw)^2$ for $z$, take the even section in all four auxiliary variables and compress their exponents by two. This preserves algebraicity by root-of-unity filters and substitution. The desired constant terms are now an ordinary complete diagonal, so Lipshitz’s theorem applies (Lipshitz 1988).

# A limit law for double deficiencies

For a uniformly chosen $\pi_n\in\operatorname{Av}_n(123)$, $\mathrm{dd}(\pi_n)/\sqrt n$ converges in law and in all positive moments to the density $$t\longmapsto \frac{256}{\sqrt\pi}t^2e^{-16t^2},\qquad t>0.$$ In particular its unscaled mean is asymptotic to $\sqrt n/(2\sqrt\pi)$, and its unscaled variance to $(3/32-1/(4\pi))n$.

Under the whole-path substitution $AB,BA,AA,BB\mapsto uu,dd,ud,du$, a uniform avoider corresponds to a uniform Dyck path of length $2n$. Let $Y_n$ denote its height at step $n$, and $m=\lfloor n/2\rfloor$. Before conditioning $2n$ fair steps to form a Dyck path, $R_i=A$ means that step $2i-1$ is up and $C_i=A$ means that step $2(n+1-i)$ is down. These pairs of bits are independent uniform across columns. The conditioning event has probability $C_n/4^n\asymp n^{-3/2}$.

Put $U_n=\lceil\sqrt n\log n\rceil$, $s_n=\lceil n^{3/8}\rceil$. For all intervals of length at most $4U_n$, the sums of the $A$-counts per column and of the $AB$-column indicators differ from their unconditional means by at most $s_n$, except on a set of conditional probability $O(n^{7/2}\exp(-c n^{1/4}/\log n))$. This follows from Hoeffding, a union bound over intervals, and division by the Dyck probability. At $i=m$, the prefix identities give $T_A(m)-k_A=Y_n/2+O(1)$ and $T_B(m)-k_B=-Y_n/2+O(1)$, including odd $n$, when $|Y_n-2h(m)|=1$. Hence for $|i-m|\le U_n$ the two differences are $(i-m)+Y_n/2+O(s_n)$ and $(i-m)-Y_n/2+O(s_n)$, respectively.

On the additional event $Y_n\le U_n$, there are no double deficiencies outside this window by monotonicity of both cumulative counts. Away from uncertainty strips of width $O(s_n)$ about $m\pm Y_n/2$, there is a double deficiency exactly when $i$ lies between the thresholds and the column is $AB$: $A$ is late and $B$ early there. On either side both tags agree. This reasoning also bounds the error when the strips overlap. The $AB$-column sum then gives $\mathrm{dd}=Y_n/4+O(s_n)$.

For $k\equiv n\bmod 2$, $k\ge0$, reflection gives $\mathbb P(Y_n=k)=b_{n,k}^2/C_n$ with $$b_{n,k}=\binom n{(n-k)/2}-\binom n{(n-k)/2-1}.$$ The binomial difference is the first binomial times $2(k+1)/(n+k+2)$. The ratio to the central binomial is bounded by $O(e^{-c k^2/n})$ by multiplying successive ratios. Thus $\mathbb P(Y_n=k)\le C(k+1)^2 n^{-3/2}e^{-c' k^2/n}$. In particular $\mathbb P(Y_n>U_n)$ is superpolynomially small. Uniform Stirling asymptotics on compact ranges of $k/\sqrt n>0$ give $\mathbb P(Y_n=k)\sim 8 k^2n^{-3/2}e^{-k^2/n}/\sqrt\pi$. With mesh $2/\sqrt n$, the density of the limit for $Y_n/\sqrt n$ is $4u^2 e^{-u^2}/\sqrt\pi$. The same Gaussian bound controls all moments. Since both statistics are at most $n$, the exceptional probabilities are negligible for every scaled moment. Rescaling $u=4t$ proves the stated law and moment asymptotics.

# Related work

Elizalde obtained fixed-point counting sums before the full joint enumeration. Vatter (Vatter 2026, sec. 4 and updates) discusses the joint question and the known $D$-finiteness of the fixed-point-only specialization. Li (Li 2026) counts position, distance, and excedances in the sector with exactly two fixed points. Smara (Smara 2026, secs. 2–4) gives the canonical coloring, the outer cut and ballot groups for derangements, to prove the Fu–Tang–Han–Zeng gamma-positivity conjecture. The present extension to all fixed-point sectors uses the three midpoint balances and an explicit four-state central transfer. Neither the two-fixed-point distance conjecture nor gamma-positivity is claimed here.

# AI Usage

OpenAI research agents extended the two-color encoding to fixed-point jumps and double deficiencies, derived the four-state transfer and its constant-term formula, and compared its coefficients against direct enumeration.

# AI Reviewers

A separate OpenAI research agent checked the source questions, the tagged-column bijection including both short-center cases, the coefficient extraction and arithmetic bound, and independently checked the joint coefficients through size ten. A separate root research audit checked the double-deficiency limit, including the conditional concentration and ballot normalization. The proof does not rely on the coefficient check.





Elizalde, Sergi. 2004. “Multiple Pattern Avoidance with Respect to Fixed Points and Excedances.” *Electronic Journal of Combinatorics* 11 (1): R51. <https://doi.org/10.37236/1804>.





Krityakierne, Tipaluck, Thotsaporn Aek Thanatipanonda, and Doron Zeilberger. 2026. “The Distribution of Double Deficiencies in Pattern-Avoiding Permutations.” <https://arxiv.org/abs/2609.10492>.





Li, Alex Chengyu. 2026. “A Two-Corner Decomposition for Fixed Points of 123-Avoiding Permutations.” <https://doi.org/10.5281/zenodo.22369862>.





Lipshitz, Leonard. 1988. “The Diagonal of a D-Finite Power Series Is D-Finite.” *Journal of Algebra* 113 (2): 373–78. <https://doi.org/10.1016/0021-8693(88)90166-4>.





Smara, Yassine. 2026. “Gamma-Positivity of the Excedance Polynomial of 123-Avoiding Derangements.” <https://doi.org/10.5281/zenodo.24798526>.





Vatter, Vincent. 2026. “An Assortment of Problems in Permutation Patterns: Unimodality, Equivalence, Derangements, and Sorting.” *Discrete Mathematics and Theoretical Computer Science* 28 (1). <https://dmtcs.episciences.org/en/articles/17543>.




