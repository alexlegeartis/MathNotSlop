# The questions

Dumitriu and Rassart (Dumitriu and Rassart 2003, sec. 4), after establishing the identities by random matrix theory, ask for a combinatorial proof of each. We give combinatorial decompositions and elementary series comparisons, not a direct path-to-path bijection of the kind suggested in their introduction to the problems.

Let $\mathcal D_k$ be the Dyck paths of length $2k$ and $\mathcal{AM}_k$ the alternating Motzkin paths of length $2k$ (odd steps fall or stay level, even steps rise or stay level). For either path let $R_i$ count rises from altitude $i$ and let $r=\sum_iR_i$. For Dyck paths $V_i$ counts visits to altitude $i$, including endpoints; for alternating Motzkin paths $L_i$ counts even-numbered level steps at altitude $i$. The intended identities are $$\begin{aligned}
 \sum_{p\in\mathcal D_k}\sum_{i\ge0}\frac{R_i(2i+3-R_i)}2
 &=\sum_{p\in\mathcal D_{k-1}}\sum_{i\ge0}{V_i+1\choose2}, \tag{1}\\
 \sum_{p\in\mathcal{AM}_k}\gamma^r\sum_{i\ge0}((i+1)R_i+\gamma iL_i)
 &=\sum_{p\in\mathcal{AM}_k}\gamma^r\sum_{i\ge0}
       \left({R_i\choose2}+\gamma{L_i\choose2}\right). \tag{2}
\end{aligned}$$ All altitude sums are finite. The first equation is printed correctly in Open Problem 1, but its right side is mistakenly indexed by $\mathcal D_k$ in Theorem 4. In Open Problem 2 the right side is mistakenly indexed by $\mathcal{AM}_{k-1}$; Theorem 5 and the worked example on p. 16 use $\mathcal{AM}_k$. The literal Open Problem 2 equation already fails at $k=2$: the left side is $\gamma$ from the path level–up–down–level, whereas the smaller right side is zero.

# The marking rule

In the contour bijection, a Dyck path of length $2k$ gives a plane rooted tree of $k$ edges. Write $N_h$ for the number of vertices at depth $h$. Multiplying the weight of each markable vertex by $1+y$ counts unordered subsets by the coefficient of $y^j$. A parent has an ordered list of child branches. If its ordinary series is $T_u=1/(1-cT_v)$, where $T_v$ is the child tree series and $c$ the edge weight, replacing $T_v$ by $T_v(1+y)$ changes the normalized parent series to $$1+\frac{p y}{1-p y},\qquad p=cT_uT_v.$$ Every list expansion is a combinatorial decomposition. In particular iterated marking uses $P y/(1-Dy)$, where $P$ is the product of successive edge factors and $D$ is the sum of their nonempty suffix products in root-to-mark order. This follows by composing $y\mapsto p y/(1-p y)$.

# Dyck paths

Put $T=1/(1-zT)$, $U=zT^2$, and $A_h=\sum_{j=1}^h U^j$. A single depth-$h$ mark has series $TU^h$ and two distinct marks at that depth have series $TU^hA_h$. The contour statistics satisfy $R_i=N_{i+1}$ and $V_h=N_h+N_{h+1}$: a visit is the first arrival at its vertex (initial root included), or the return from a child. Also $$R_i(2i+3-R_i)/2=(i+1)R_i-{R_i\choose2}.$$ Thus the left side of (1), summed with $z^k$ and divided by $T$, is $\sum_{h\ge0}(hU^h-U^hA_h)$.

Marking both depth $h$ and depth $h+1$ starts, at the root of a depth-$h$ subtree, with the series $T(1+y)/(1-Uy)$. Applying the marking rule $h$ times gives $$T\left(1+\frac{U^h(1+U)y}{1-[U+(1+U)A_h]y}\right).$$ Its linear and quadratic coefficients sum to $TU^h(1+U)^2(1+A_h)$, counting $V_h+{V_h\choose2}$. The one-fewer-edge shift contributes $z$ on the right, and $z(1+U)^2=U$ because $T=1+U$. After division by $T$, the required comparison is $$\sum_{h\ge0}hU^h=\sum_{h\ge0}\bigl(U^{h+1}+U^hA_h+U^{h+1}A_h\bigr).$$ At exponent $n\ge1$ the first summand on the right occupies slot $1$. The other two families have $h+j+\epsilon=n$, $1\le j\le h$, $\epsilon\in\{0,1\}$; send each to slot $2j+\epsilon$. These are exactly the remaining slots $2,\ldots,n$.

# Alternating Motzkin paths

If the Motzkin height after step $t$ is $m_t$, the lifted Dyck height is $2m_t+(t\bmod2)$. The permitted steps lift to up or down steps, and the inverse is the floor of half the height. Under the contour map $R_i=N_{2i+2}$, $L_i=N_{2i+1}$; the even-numbered rise creates a vertex of positive even depth and the odd-numbered level step creates a vertex of odd depth corresponding to an even-numbered level step by the parity balance at each altitude. Equivalently, on even steps the up moves are precisely the rises and on odd steps the up moves are precisely the level steps. The number of odd and even level steps at each altitude are equal because at Dyck height $2i+1$, up arrivals at that height and even down departures are paired by their common vertices in the contour tree.

Give each edge entering even depth weight $z\gamma$ and each edge entering odd depth weight $z$. The even- and odd-rooted tree series are $$T_0=\frac1{1-zT_1},\qquad T_1=\frac1{1-z\gamma T_0}.$$ Let $A=zT_0T_1$, $B=\gamma A$, and $X=AB$. The factors along root-to-mark depth are $A,B,A,B,\ldots$. Denote their products and suffix sums by $P_h,D_h$. Grouping the suffixes by length yields $$\begin{aligned}
 P_{2i}&=X^i,&D_{2i}&=B(1+A)\sum_{j=0}^{i-1} X^j,\\
 P_{2i+1}&=AX^i,&D_{2i+1}&=A+(1+A)X\sum_{j=0}^{i-1}X^j .
 \end{aligned}$$ Single marks have series $T_0P_h$ and double marks have series $T_0P_hD_h$. The left side of (2), divided by $T_0$, is $\sum_{i\ge0}i(1+B)X^i$; the right side is $$\sum_{i\ge0}X^iD_{2i}+B\sum_{i\ge0}X^iD_{2i+1}.$$ The two ordinary suffix families on the right have weight $(B+X)X^{i+j+\epsilon}$ for $0\le j<i$, $\epsilon\in\{0,1\}$. At $n=i+j+\epsilon$, the index $2j+\epsilon$ runs through $0,\ldots,n-1$. The part with $B$ therefore supplies the $nB$ slots at exponent $n$. The part with $X$ supplies the first $n$ ordinary slots at exponent $n+1$; the exceptional suffix $BA X^i=X^{i+1}$ supplies the last one. This proves (2) for formal $\gamma$.

# Related Work

The identities themselves and their random-matrix proof are due to the work cited by Dumitriu and Rassart. Their Section 3 gives explicit bijections for other identities; the present marked-tree proof is an independent enumerative argument for the two in their Section 4.

# AI Usage

An OpenAI research agent found the shared list-marking rule, the alternating-path lift, and the printed index discrepancies.

# AI Reviewers

A separate OpenAI research agent independently checked the original formulas and examples, the contour statistics, the marking and parity algebra, and the coefficient comparisons.





Dumitriu, Ioana, and Etienne Rassart. 2003. “Path Counting and Random Matrix Theory.” *The Electronic Journal of Combinatorics* 10: R43. <https://emis.de/ft/7251>.




