# Poisson limits on arbitrary moving diagonals of weighted staircase tableaux (2012)

## Question

Hitczenko and Janson (Hitczenko and Janson 2014), Examples 7.3 and 7.4 (2012 manuscript, p. 26), ask for the distributions of the total and $\alpha$-symbol counts along lines $i+j=k$, and conjecture a Poisson limit as $n,k\to\infty$.

> We conjecture that the distribution is asymptotically Poisson as $n,k\to\infty$.

The fixed-distance limit, including independence of $\alpha,\beta$ counts, was subsequently obtained by Lohss (Lohss 2016). The original moving-line range is broader.

<div class="theorem">

**Theorem 1**. *Fix the positive weights $\alpha,\beta$, allowing their infinite limits as in the original convention. For any fixed $q\ge1$ and distinct $2\le k_l(n)\le n$ with $\min_l k_l(n)\to\infty$, record the normalized position $i/k_l(n)$ of every $\alpha$ and $\beta$ symbol on $i+j=k_l(n)$. The resulting $2q$ point processes converge jointly to mutually independent Poisson point processes on $[0,1]$, of intensity $(1-u)\,du$ for $\alpha$ and $u\,du$ for $\beta$. In particular the counts converge to independent Poisson variables of mean $1/2$ and the total to Poisson mean $1$.*

</div>

## Tableau to a colored Ewens permutation

The staircase shape has $n$ mandatory diagonal symbols. An off-diagonal nonempty box $(i,j)$ has $\alpha$ on its row diagonal and $\beta$ on its column diagonal. Delete rows with diagonal $\beta$ and columns with diagonal $\alpha$, and label surviving rows by $x=i$ and columns by $y=n+1-j$. Replace $\alpha$ by an up arrow and $\beta$ by a left arrow. This is the alternative tableau bijection (Hitczenko and Janson 2014), with box labels $x<y$.

Write $a=1/\alpha$, $b=1/\beta$, $\theta=a+b$. A free column (no up arrow) stands for a black root, and a free row (no left arrow) a white root. Their numbers are $n-N_\alpha$ and $n-N_\beta$ where $N_\alpha,N_\beta$ are original symbol counts. Thus up to a common factor the tableau weight is $a^{\#\mathrm{black\ roots}}b^{\#\mathrm{white\ roots}}$.

By Nadeau’s alternative forest bijection (Nadeau 2011), row vertices are white, column vertices black; each white vertex is smaller than all descendants and its black children have decreasing root labels, while a black vertex is larger than all descendants and its white children have increasing root labels. An up arrow at $(x,y)$ means that black $y$ is a child of white $x$, and a left arrow means white $x$ is a child of black $y$. His postorder bijection maps a tree to a word ending in its maximum for black root, minimum for white root. Turn each word into a directed cycle, retaining its root color. Rotating a cycle to put the color-determined extremum last gives the inverse. Hence the weighted tableau corresponds to a permutation with colored cycles, weight $a^{\#\mathrm{black}}b^{\#\mathrm{white}}/(\theta)_n$, where $(\theta)_n=\theta(\theta+1)\cdots(\theta+n-1)$.

For each cell set $E_{xy}=[1,x]\cup[y,n]$ of cardinality $k=i+j$. Restrict the permutation to this set by deleting other labels from its cycles, retaining colors. Let $R$ denote the successor in the restricted cycles. The exact box condition is $$\begin{array}{ll}
\beta: & R(x)=y,\quad R(y)<x\ \text{or }R(y)=x\text{ in a black two-cycle},\\
\alpha: & R(y)=x,\quad R(x)>y\ \text{or }R(x)=y\text{ in a white two-cycle}.
\end{array}
\tag{1}$$ Here the first successor condition applies to either alternative in its row.

To see this, a nonroot white vertex $x$ in a postorder word is followed by a larger vertex. Its black parent $y$ is the maximum in the consecutive run of entries larger than $x$ immediately following $x$, up to the first smaller entry or the end. Indeed later white sibling roots before $y$ are larger than $x$, and all their descendants are between $x$ and $y$; after $y$ and before its own white parent (if any), later black siblings have smaller maxima. The reverse rule for a nonroot black $y$ is its white parent, the minimum of the subsequent run of smaller entries. The sign of the immediate successor difference determines a nonroot color. In a cycle containing $x,y$, the color-determined extremal root belongs to $E_{xy}$, so deletion preserves the terminal root in its linear representation. The run condition translates to the two consecutive successor relations in (1), including the terminal-root wrap-around. In the two-cycle case the color specifies which endpoint is the root. If both endpoints lie in different cycles neither event occurs.

The colored Ewens law is consistent under restriction to subsets, as is also shown by the following construction. For $\theta>0$ take stick-breaking frequencies $p_c=V_c\prod_{d<c}(1-V_d)$ with $V_c$ independent $\operatorname{Beta}(1,\theta)$. Independently assign each label an index of probability $p_c$ and a uniform angle in $[0,1)$, cyclically ordered within each index. Independently color each cycle black with probability $a/\theta$ or white with probability $b/\theta$. The probability of any partition into blocks of sizes $n_1,\ldots,n_t$ is $\theta^t\prod_j(n_j-1)!/(\theta)_n$: this follows by conditioning on whether the first stick is unused or hosts block $j$ and integrating its beta law. Conditional cyclic order is uniform, yielding the claimed Ewens law and restriction consistency. For $\theta=0$ use one cycle with uniform order and the prescribed fair color.

Using (1), two prescribed consecutive edges on distinct vertices have probability $1/[(\theta+k-1)(\theta+k-2)]$ by contracting edges. The corresponding predesignated black or white two-cycle has probability $a$ or $b$ times the same denominator by removal of that cycle. Summing the lower or upper successor possibilities gives $$P(\beta)=\frac{i-1+a}{(k+\theta-1)(k+\theta-2)},\qquad
P(\alpha)=\frac{j-1+b}{(k+\theta-1)(k+\theta-2)},$$ recovering the original marginal formulas, with the original exceptional $k=2,\theta=0$ convention.

## Exact joint law and stabilization

For any finite list of off-diagonal cells, let $U$ be the union of their exterior sets $E_{xy}$. Introduce variables $z_{e,\alpha},z_{e,\beta}$ for the indicated symbols. For nonempty $D\subset U$, sum over all directed cycles $C$ on $D$: $$B(D)=\sum_C [a M(C,\mathrm{black})+b M(C,\mathrm{white})].$$ Here $M$ is the monomial obtained by applying (1) to the requested cells whose endpoints lie in $D$, restricting the cycle to the corresponding exterior set for each cell. Set $F(\emptyset)=1$ and $$F(V)=\sum_{\substack{D\subset V\\\min V\in D}}B(D)F(V\setminus D),\qquad V\ne\emptyset.$$ The joint PGF is exactly $F(U)/(\theta)_{|U|}$ by choosing the cycle containing the smallest member and recursing. For $\theta=0$ average the monomials over the uniform single cycle and its color instead.

For one line $i+j=k$, the union is $[1,k-1]\cup[n+2-k,n]$. When $n\ge2k-2$ these are disjoint; order-preserving relabeling identifies them with the endpoint/exterior sets for size $2k-2$. By consistency, the whole finite vector of symbols along that line stabilizes exactly from size $2k-2$ onward.

## Moving lines: local independence in cycle coordinates

Condition on the paintbox frequencies and marks. Retain a fixed finite set of cycles with total frequency $P_J$ and minimal positive frequency $\eta>0$. Restrict positions $u=i/k$ to $[\epsilon,1-\epsilon]$; remove both restrictions at the end. Consider $r$ requested distinct cells with distinct endpoints and sizes $k_e\to\infty$. The desired symbol specifies an ordered source and target via (1); put $w_\beta(u)=u$, $w_\alpha(u)=1-u$. We prove, uniformly for such bulk tuples, $$\left(\prod_e k_e\right)P(\text{specified symbols in retained cycles}\mid p)
-\prod_e P_J w_{t_e}(u_e)\to0. \tag{2}$$ Fix a choice of retained cycle $c_e$ for each endpoint pair, giving factor $\prod_e p_{c_e}^2$. Their source angles $U_e$ are independent uniform; write each target angle as $U_e+v_e/k_e$ modulo one. After multiplication by $\prod k_e$, the $v_e$ have Lebesgue integration on $[0,k_e]$.

Fix source angles distinct within each cycle (a probability-one event), fixed $v_e\ge0$ and $R>\max v_e$. The windows $[U_e,U_e+R/k_e]$ are eventually disjoint in cycle-angle space and contain no other specified endpoints. Within window $e$ rescale by $k_e$ and count only labels in $E_e$, marked lower or upper. There are $(u_e+o(1))k_e$ lower and $(1-u_e+o(1))k_e$ upper ordinary labels. Along any tuple subsequence with limiting $u_e$, the local point processes converge jointly to independent marked Poisson processes with rates $p_{c_e}u_e$ and $p_{c_e}(1-u_e)$. Indeed each ordinary label contributes to their joint Laplace functional a factor $1-\sum_e q_{\mathrm{label},e}$ because the windows are disjoint; $q_{\mathrm{label},e}$ is zero outside $E_e$ and otherwise equals $p_{c_e}/k_e$ times the appropriate test integral. The maximum contribution is $O(1/\min k_e)$, the sum converges to the negative log Laplace functional of the independent Poisson laws, and the sum of squares vanishes.

For the specified event there are no exterior ordinary labels in $(0,v_e)$, and the next exterior label has the correct side. First require it before $R$; the complement has probability bounded by a sum of $\exp[-p_{c_e}(R-v_e)/2]$ for large $n$, since each exterior set contains at least $k_e-2r$ ordinary labels. This also covers the exceptional two-cycle. Letting $R\to\infty$, the limiting factor is $\exp(-p_{c_e}v_e)w_{t_e}(u_e)$ for each cell. For domination all specified arcs must be empty; choosing the largest $v_e$ gives an integrable bound $\exp[-\eta\max_e v_e/2]$, by the independent positions of at least $k_e-2r$ ordinary labels. Dominated convergence integrates each factor to $w_{t_e}(u_e)/p_{c_e}$. Multiplying by the endpoint index probabilities and summing all retained choices gives (2). Compactness of the position coordinates ensures uniformity: a violating tuple sequence would have a subsequence with converging positions to which the same argument applies.

## Overlapping endpoints and Poisson convergence

For mixed factorial moments, repeated cells are either excluded or require both different symbols and contribute zero. The remaining endpoint tuples form a simple graph whose edges are the requested cells. Each connected component must belong to one retained cycle. Select a spanning tree in each component; independent uniform angles become independent root angles and tree edge differences modulo one, by triangular integration from the roots. Scaling the differences by their respective $k_e$ and keeping just the tree arc-emptiness constraints gives an upper bound $C_{r,\eta}\prod_{\mathrm{tree}\ e}1/k_e$ by the same maximal-arc estimate.

In each connected component, edge differences in integer endpoint labels are predetermined ($y-x=n+1-k_e$), so one label determines all others. There are at most $\min_{e\ \mathrm{in\ component}} k_e$ choices for it. A component of $v$ vertices contributes at most a constant times $(\min k_e)^{2-v}$ after multiplying the tree bound, since the tree has $v-1$ edges. Every overlapping component has $v\ge3$, hence gives $o(1)$; there are only finitely many endpoint incidence patterns for a fixed factorial moment. The same bound shows omitted overlapping tuples have negligible contribution to the product approximation in (2).

Expand mixed factorial moments of counts in finitely many disjoint test intervals on each line and for each symbol. Equation (2) and Riemann sums give the mixed factorial moments of independent Poisson variables with means $P_J\int_I w_t(u)\,du$. The overlapping terms vanish. Ordinary moments follow from factorial moments, tightness from first moments, and uniqueness from the Poisson exponential moments, proving joint convergence under the truncations.

Finally, conditional on the paintbox, the chance of any symbol in cycle $c$ at a cell is at most $$2p_c^2\,\mathbb E \frac1{M+1}\le \frac{2p_c}{k-1},
\qquad M\sim \operatorname{Bin}(k-2,p_c).$$ Indeed the pair must be assigned to $c$ and adjacent in a uniform cycle of $M+2$ exterior vertices. The inequality follows by summing the binomial law. Over each line, omitted cycles cost at most $2(1-P_J)$ expected symbols; endpoints outside the bulk cost at most $4\epsilon+o(1)$. Markov’s inequality removes both truncations. The limiting law, as $J\to\infty$ and $\epsilon\to0$, does not depend on the paintbox, so bounded convergence yields the annealed result. Tightness of counts and approximation of continuous tests by interval steps establish the point-process statement on the compact interval. This proves the theorem.

## Related work and scope

The alternative forest bijection and Ewens representation build on Nadeau’s existing combinatorics (Nadeau 2011). Hitczenko–Janson’s finite marginal probabilities and Lohss’s fixed-distance Poisson theorem are known; the new proof treats arbitrary growing lines with no restriction on their distance from the main diagonal and gives the finite joint law. The original weights are fixed (their limiting infinite convention is allowed); no result for a growing number of lines or for varying weights is asserted. Targeted searches found no exact full moving-line closure.

## AI Usage

OpenAI Dot derived the restricted-successor criterion, the finite recursion, and the moving-line limit proof, and checked the original literature. Finite exact enumeration up to size seven was used as a sanity check on the successor rule, not as a proof.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original source, bijections, local Poisson approximation, overlap estimates and truncation. No human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-hj" class="csl-entry">

Hitczenko, Paweł, and Svante Janson. 2014. “Weighted Random Staircase Tableaux.” *Combinatorics, Probability and Computing* 23: 1114–47. <https://doi.org/10.1017/S0963548314000327>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-lohss" class="csl-entry">

Lohss, Amanda. 2016. “The Asymptotic Distribution of Symbols on Diagonals of Random Weighted Staircase Tableaux.” *Random Structures & Algorithms* 49: 795–818. <https://doi.org/10.1002/rsa.20665>.

</div>

<div id="ref-nadeau" class="csl-entry">

Nadeau, Philippe. 2011. “The Structure of Alternative Tableaux.” *Journal of Combinatorial Theory, Series A* 118: 1638–60. <https://doi.org/10.1016/j.jcta.2011.01.012>.

</div>

</div>
