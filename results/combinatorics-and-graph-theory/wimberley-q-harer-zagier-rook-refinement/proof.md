# Historical question and scope {#historical-question-and-scope .unnumbered}

Conjecture 5.2 in Wimberley's MIT report dated February 2013 [@wimberley2013], restated as equations (5.3)--(5.4) in the 2014 revision [@wimberley2014], is the sum of (2) over $k$. Remark 5.5 in the revision credits Dennis Stanton with a full basic-hypergeometric proof and notes that a combinatorial proof was not known. Wimberley explicitly evaluates the $k=n$ case in Proposition 5.9; Proposition 5.6 treats $s=0$. We give the separate weighted count for each actual $k$ and arbitrary left-extended rectangles. This is not a new proof claim for the conjecture's historical status, nor a direct bijection to the factored right-hand side. Write $[j]_q=(1-q^j)/(1-q)$, use the associated $q$-factorial and Gaussian binomial conventions, and read all expressions polynomially.

::: theorem
[]{#thm label="thm"} Fix nonnegative integers $r,t,s$. Take Ferrers boards with weakly increasing row lengths $s\le\mu_1\le\cdots\le\mu_r\le s+t$, and place one rook in each row and at most one in each column. Set $$W_{r,t,s,k}(q)=\sum_{(\mu,C)}q^{\operatorname{inv}(C)+|\mu|-\binom{r+1}{2}},$$ where the sum is restricted to placements with exactly $k$ rooks in columns $1,\ldots,s$; $\operatorname{inv}$ is the Garsia--Remmel uncancelled-square statistic used by Wimberley. Put $b=r-k,\ a=t-b,\ c=k,\ N=r+t=a+2b+c$, and set $T_j=\prod_{i=1}^j(1+q^i)$. Then $W_{r,t,s,k}=0$ unless $0\le k\le\min(r,s)$ and $a\ge0$. In the feasible range, $$W_{r,t,s,k}(q)=q^{r(s-k)+\binom{k}{2}}
 \frac{[s]_q!}{[s-k]_q!}\,
 \frac{[N]_q!}{[a]_q![c]_q!\prod_{i=1}^b[2i]_q}
 \frac{T_{a+b+c}T_b}{T_{a+b}T_{b+c}}.                  \tag{1}$$ For $r=t=n$ this is exactly the $k$-th summand of Wimberley's equation (5.4): $$q^{n(s-k)+\binom{k}{2}} [2n-1]_q!!
 \begin{bmatrix}s\\k\end{bmatrix}_q\!
 \begin{bmatrix}n\\k\end{bmatrix}_q\prod_{i=1}^k(1+q^{n+i}).    \tag{2}$$
:::

::: proof
*Proof.* Read the rows in increasing-length order. Start with $s$ available old columns. Before each row, open new columns (in their order) until the board has the requisite length. Now close the column chosen by the rook, removing it from the list. After the last row open any remaining new columns up to column $s+t$. The word of $t$ openings and $r$ closings, together with the choices, reconstructs the board and all rooks. If a row has $h$ available columns and $d$ of them are to the right of its rook, its weight is $q^{h-1+d}$: $h-1=\mu_i-i$, and the uncancelled squares in that row are those $d$ positions.

At a prefix let $A$ be the number of available new columns, $B$ the number of new columns already closed, and $C$ the number of old columns already closed. An opening has weight $1$. A new closing separates a factor $q^{s-C}$, with remaining weight $q^{A-1+d}$, where $0\le d<A$. An old closing has weight $q^{2A}$ times $q^{s-C-1+d_{\rm old}}$, where $0\le d_{\rm old}<s-C$. These old-column ranks can be chosen independently, since the number of old columns remaining depends only on $C$ and the new-column order is unaffected. Summed over all old choices they contribute $$q^{\sum_{C=0}^{k-1}(s-C-1)}[s]_q!/[s-k]_q!.$$ From the new closings, $\sum_{\rm new}(s-C)=(s-k)b+\sum_{\rm old}B$: each pair of a new and an old closing contributes once according to their order. Move the factors $q^B$ to old closings. The total prefactor is $q^{r(s-k)+\binom{k}{2}}[s]_q!/[s-k]_q!$. What remains is a weight sum $E(a,b,c)$ for paths of these three types with weights $1,q^{A-1}[A]_q,q^{2A+B}$, respectively.

Using the last step gives $E(0,0,0)=1$, $E=0$ for negative indices, and otherwise $$E(a,b,c)=E(a-1,b,c)+q^{2a+b}E(a,b,c-1)+q^a[a+1]_q E(a+1,b-1,c).$$ This determines $E$ by induction on $a+2b+c$. Let $F$ denote the product of the last two fractions in (1). Put $x=q^a,y=q^c,z=q^b$. The ratios of the three proposed recurrence terms to $F(a,b,c)$ are $$\frac{(1-x)(1+xz)}{(1-xyz^2)(1+xyz)},\quad
 \frac{x^2z(1-y)(1+yz)}{(1-xyz^2)(1+xyz)},\quad
 \frac{x(1-z)(1+yz)}{1-xyz^2}.$$ An out-of-range term vanishes through its numerator. The ratios sum to $1$ after multiplication by their common denominator and expansion. Thus $E=F$, also at special $q$ by polynomial continuation. For the square case, $a=c=k,b=n-k$. Substituting $\prod_{i=1}^{b}[2i]_q=[b]_q!T_b$ and $[2n]_q!=[2n-1]_q!![n]_q!T_n$ gives (2). ◻
:::

# Relation to earlier work {#relation-to-earlier-work .unnumbered}

The board-to-boundary correspondence is Kerov's, as explained in [@wimberley2014 Section 2]; the row weighting is that of Garsia and Remmel [@garsiaremmel]. The residual recurrence can also be read as a normal-ordering recurrence for $DU=q^2UD+Q,\ QU=qUQ,\ DQ=qQD$. Mansour, Oussi and Schork give normal-order coefficient sums for the encompassing two-parameter algebra [@mos]. Their separately evaluated Blumen specialization uses the swapped parameter relation and does not supply (1).

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the old/new-column weight separation, the recurrence and its product evaluation. Exact integer checks independently enumerated small Ferrers board placements by $k$ and compared the formula with a separate path transfer. The proof does not rely on these checks.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot reviewer checked Wimberley's original statement and earlier-proof credit, the recurrence evaluation and the scope of the termwise refinement. No formal proof-assistant verification is claimed.
