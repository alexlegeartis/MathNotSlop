::: slopquestion
We do not have a complete enumeration of this collection of permutations
:::

Let $C_r=\binom{2r}{r}/(r+1)$ be the Catalan numbers. We count nonempty permutations, adding one for the empty permutation if desired.

::: theorem
**Theorem 1**. *For every $k\ge1$ put $$E_k(z)=\sum_{r=1}^k C_{r-1}\sum_{f,g=0}^{k-r}
 \frac{(2r-2+f+g)!}{(2r-2)!\,f!\,g!}z^{2r+f+g}.$$ The ordinary generating function of nonempty $k$-good permutations is $$G_k(z)=\frac{z^{2k}}{1-2z-z^2M(z)-E_k(z)},\qquad
 M=1+2zM+z^2M^2.$$ Writing $D_k=1/4-E_k(1/4)>0$, for fixed $k$, $$[z^n]G_k(z)\sim
 \frac{4^{-2k}}{4D_k^2}\frac{4^n}{\sqrt\pi\,n^{3/2}}.$$ Thus $4^{-2k}/(4D_k^2)$ is the limiting fraction among $321$-avoiders.*
:::

::: proof
*Proof.* A point of a $321$-avoider cannot be both an upper and a lower member of inversions. The upper members form an increasing chain, as otherwise a descending pair could be extended below to a $321$; the lower members similarly form an increasing chain. A nonempty $k$-good permutation has no point outside these two chains. Write their points in increasing order as $U_1,\ldots,U_m$ and $L_1,\ldots,L_n$.

Encode the order in positions by a path $P$ and the order in values by a path $Q$, from $(0,0)$ to $(m,n)$, with east steps for upper and north steps for lower points. No inversion has a lower point as its upper member, so on each antidiagonal $t$ one has $x_P(t)\ge x_Q(t)$, where $x$ is the horizontal coordinate. Indeed the $i$th east step of $P$ is no later than its counterpart of $Q$. Conversely such a pair specifies the two orders on the chain labels and hence a $321$-avoider; every cross-chain inversion has the designated orientation. Whenever all points lie in the required skew blocks, each has an inversion and the labels are the unique inversion ranks. Thus this correspondence is injective and onto for the class once the covering condition is imposed.

The neighbors of $U_i$ in the inversion relation are an interval of lower indices, whose endpoints are nondecreasing in $i$: they are determined by the number of north steps preceding the $i$th east step of $P$ and $Q$. Hence, if any chosen $k$ upper and $k$ lower points form a complete bipartite inversion relation, their full bounding index rectangle consists of inversions. Inside it one may choose consecutive $k$ upper and consecutive $k$ lower indices, including any designated point of the original occurrence. Consequently it suffices to cover all indices by consecutive $k\times k$ inversion rectangles.

Such a rectangle on indices $i+1,\ldots,i+k$ and $j+1,\ldots,j+k$ exists exactly when $U_{i+k}$ precedes $L_{j+1}$ in $P$ and $L_{j+k}$ precedes $U_{i+1}$ in $Q$. Equivalently, on antidiagonal $t=i+j+k$, $$x_P(t)\ge i+k,\qquad x_Q(t)\le i.$$ Put $d(t)=x_P(t)-x_Q(t)$. A rectangle on this antidiagonal is possible precisely when $d(t)\ge k$; all allowed $i$ are between $x_Q(t)$ and $x_P(t)-k$, with $j=t-k-i$. These indices are in bounds by the endpoint constraints on the paths. Taking all of them covers exactly the intervals of upper and lower indices $$[x_Q(t)+1,x_P(t)],\qquad
 [t-x_P(t)+1,t-x_Q(t)].$$ Call a time wide if $d(t)\ge k$. Both endpoints of each interval are nondecreasing in $t$.

For global coverage, the first wide time $t_0$ must have $x_Q(t_0)=0$ and $t_0=x_P(t_0)$, so $d(t_0)=t_0=k$ since the width changes by at most one. Thus the first $k$ steps widen. Reflection and time reversal give the last $k$ narrowing steps. Between successive wide times $s<t$ the intervals leave no missing index exactly when $$x_Q(t)\le x_P(s),\qquad t-x_P(t)\le s-x_Q(s).$$ For $t=s+1$ these hold automatically. Otherwise all intermediate times are narrow and $d(s)=d(t)=k$. The conditions become $$a=x_Q(t)-x_Q(s)\le k,\qquad
 b=(t-x_P(t))-(s-x_P(s))\le k.$$ Because the intervals' endpoints are monotone, the endpoint and successive-interval conditions are necessary and sufficient for full coverage in both chains.

The width walk has four step types: increase (east in $P$, north in $Q$), decrease (north in $P$, east in $Q$), and two colors of horizontal steps (both east, or both north). It is nonnegative, begins and ends at zero, and uniquely reconstructs the two paths. Its first and last $k$ steps contribute $z^{2k}$. Between them split the walk at returns to height $k$. Each component is either a one-step colored horizontal ($2z$), a strict upward excursion ($z^2M$), or a strict downward excursion obeying the bounds on $a,b$. The usual first-return decomposition yields $M=1+2zM+z^2M^2$.

A downward excursion with $r$ decreases, $r$ increases, $f$ both-east steps and $g$ both-north steps contributes $a=r+f$, $b=r+g$. Hence $1\le r\le k$, $0\le f,g\le k-r$. Reflecting and erasing horizontals gives a primitive Dyck path of semilength $r$, counted by $C_{r-1}$, whose height at most $r$ also assures nonnegative original width. Insert $f+g$ horizontals in its $2r-1$ interior slots and choose their colors in sequence. The count is $$C_{r-1}\binom{2r-2+f+g}{f+g}\binom{f+g}{f}.$$ This is reversible, so the downward-excursion GF is $E_k$. Arbitrary concatenation of the three allowed components satisfies every covering constraint, and the unique return decomposition proves the GF.

Finally $M(z)=(1-2z-\sqrt{1-4z})/(2z^2)$. The polynomial $E_k$ counts a proper subset of the unrestricted reflected upwards primitive excursions (it omits semilength $k+1$). Thus $E_k(1/4)<(1/4)^2M(1/4)=1/4$. For $|z|\le1/4$ absolute values bound $|2z+z^2M+E_k|$ by $1/2+1/4+E_k(1/4)<1$. The radical expression then gives analyticity in a dented domain beyond this disk except at $1/4$. Its denominator there is $D_k+\frac12\sqrt{1-4z}+O(1-4z)$, and the leading nonanalytic term in $G_k$ is $-4^{-2k}\sqrt{1-4z}/(2D_k^2)$. Square-root transfer [@fs] and the Catalan asymptotic prove the assertion. ◻
:::

#### Exact check.

Independent enumeration of all permutations of length at most eight checked $321$-avoidance and coverage by all occurrences of $\iota_k\ominus\iota_k$ for $k=1,2,3,4$. Every coefficient matched the formula. Including the empty permutation, the rows for $k=1,2,3,4$ through length eight are respectively $$\begin{array}{c|rrrrrrrrr}
 k\backslash n&0&1&2&3&4&5&6&7&8\\\hline
1&1&0&1&2&6&18&57&186&622\\
2&1&0&0&0&1&2&6&20&68\\
3&1&0&0&0&0&0&1&2&6\\
4&1&0&0&0&0&0&0&0&1
\end{array}$$ This replay is not a proof substitute.

#### Relation to the source and priority.

Theorem 11 of [@aabrsw] already relates inversion-rank pairs to subdirect products of chains. Its Lemma 12 and following paragraph already enumerate lengths $2k+\ell$ for $0\le\ell\le k+1$. Our formula recovers them: all strict downward excursions of length at most $k+1$ meet the bounds on $a,b$ (a violation would require at least $k+2$ steps), so replacing $E_k$ by $z^2M$ does not change those coefficients and gives the middle series $(1-4z)^{-1/2}$. Its Proposition 14 already gives the limiting fraction $4/9$ for $k=1$; our $E_1=z^2$ yields precisely this value. The new result is the uniform formula and fixed-$k$ proportion for the collection explicitly left unenumerated, not the separate higher-rank Conjecture 15. Exact title, phrase, author, archival and corpus checks before and after the proof found no later exact match; they do not establish absolute priority. Main README blob cdd327e4 lists the distinct Conjecture 15 note, and the final full Left to Solve, VibeMathed, Eve catalog and mathematics searches (95,437; 1,546; 498; 13,031 records, respectively) returned no matching records. No prize is claimed.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the antidiagonal covering criterion, excursion decomposition and asymptotic formula, compared the primary statement and conducted priority screening. An independent exhaustive small-order replay tested the formula. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original enumeration question, rank-chain bijection, covering-square criterion, excursion decomposition and asymptotic transfer, and replayed the exact finite sanity check for all permutations through length eight.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
