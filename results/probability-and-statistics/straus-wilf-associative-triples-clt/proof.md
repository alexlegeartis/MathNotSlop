# The conjecture

Let $F(i,j)$, $1\le i,j\le n$, be independent uniform symbols from $[n]$. Let $X_n$ count ordered triples $(i,j,k)$ satisfying $F(F(i,j),k)=F(i,F(j,k))$. According to [Brockwell (1967), pp. 842–843](https://doi.org/10.4153/CJM-1967-079-3), Straus and Wilf conjectured asymptotic normality of the standardized count. Brockwell proved the mean and variance asymptotics but explicitly states, on p. 843, “The asymptotic normality remains an open question.”

<div class="theorem">

For every fixed integer $r\ge1$, the cumulants satisfy $|\kappa_r(X_n)|=O_r(n^2)$. Consequently, with $\mu_n=\mathbb E X_n$, $\sigma_n^2=\operatorname{Var}X_n$, $$(X_n-\mu_n)/\sigma_n\Longrightarrow N(0,1).$$ All fixed normalized moments converge; odd standardized moments are $O_r(n^{-1})$ and fixed even standardized moments differ from the Gaussian moments by $O_r(n^{-2})$ for $r\ge4$.

</div>

# The six-label motif

For $i,j,k,a,b,c\in[n]$ let $I(i,j,k,a,b,c)$ indicate the simultaneous requests $$F(i,j)=a,\quad F(j,k)=b,\quad F(a,k)=c,\quad F(i,b)=c.$$ Then $X_n=\sum I(i,j,k,a,b,c)$, because for each associative triple the three auxiliary values are unique. Write a request as $(x,y,z)$ for $F(x,y)=z$; its input cell is $(x,y)$. Before identifying labels the four requests are $$E_1=(i,j,a),\quad E_2=(j,k,b),\quad E_3=(a,k,c),\quad E_4=(i,b,c).$$ For any identification of labels, discard incompatible assignments (same input, different output), and collapse duplicate requests. Let $v$ be the number of distinct labels and $e$ the number of distinct cells. The resulting indicator depends exactly on these $e$ independent entries.

<div class="lemma">

For every compatible quotient of the motif:

1.  $v-e\le2$.

2.  Any nonempty subset $S$ of the distinct requests covers at least $|S|+v-e$ labels, counting both input and output labels.

3.  Every input cell alone contains at least $v-e$ labels.

</div>

<div class="proof">

*Proof.* If $e=4$, the uncontracted motif has six labels, one for each pair of requests and each occurring in just those two requests. Thus one, two, three and four requests cover respectively $3,5,6,6$ labels, at least $|S|+2$. Identifying labels into $v$ classes deletes at most $6-v$ distinct labels from any subset, proving the second part with $v-e=v-4$. The same argument starting from a two-label input proves the third part. The first is immediate.

If $e=3$, one pair of requests has been identified. Just three possible pairs can be equal with only two independent identifications, namely $(E_1,E_4)$, $(E_2,E_3)$, $(E_3,E_4)$; every other pair requires at least three. Thus $v\le4$. If $v\le3$, the inequalities for one and two requests follow because a request has a label and any two distinct cells use at least two labels; the full set covers $v$ labels as required. The input inequality is trivial. If $v=4$, the surviving requests in the three possible cases are respectively $$\begin{array}{lll}
 (i,j,a)&(j,k,j)&(a,k,a),\\
 (i,j,j)&(j,k,b)&(i,b,b),\\
 (i,j,i)&(j,k,k)&(i,k,c).
\end{array}$$ Every input has two labels, and any pair of requests covers at least three, with the full set covering four. They also show that a quotient with four labels cannot have fewer than three distinct cells.

If $e=2$, therefore $v\le3$. For $v\le2$ the assertions are trivial. If $v=3$, a triple coincidence of requests is impossible: any three original requests cover all six original labels, and equality of the three triples would identify every label with one of three coordinate classes; a shared vertex appears in two different coordinate positions among any three requests, identifying at least two classes. Thus the four requests fall into two pairs. The possibilities $(12)(34)$ and $(13)(24)$ each leave at most two labels. In $(14)(23)$ one has $a=b=c=j$, leaving the distinct labels $i,j,k$ and requests $(i,j,j),(j,k,j)$. Each uses two distinct labels and both together use three. This proves all assertions. Finally $e=1$ forces all six labels equal, and the assertions hold directly. ◻

</div>

# Connected cumulant counting

Use the classical joint cumulant formula for bounded variables $Y_1,\ldots,Y_r$: $$\kappa(Y_1,\ldots,Y_r)=\sum_{\mathcal P}
 (|\mathcal P|-1)!(-1)^{|\mathcal P|-1}
 \prod_{B\in\mathcal P}\mathbb E\prod_{i\in B}Y_i ,$$ where $\mathcal P$ ranges over set partitions of $[r]$. By multilinearity the ordinary cumulant of $X_n$ is a sum over ordered $r$-tuples of elementary indicators. Join two indicator copies when their input-cell sets intersect, irrespective of requested outputs. A disconnected graph partitions independent groups of variables, so its joint cumulant is zero.

Fix a connected tuple, and a partition $\mathcal P$ giving a nonzero product of block moments. Inside any block $B$ its requests must be compatible; let $d_B$ count the distinct input cells in that block. Then the product equals $n^{-D}$ for $D=\sum_B d_B$. Let $V$ denote the number of distinct labels in the entire tuple. We claim $$V-D\le2.$$ Order the motif copies along a connected traversal so that each except the first shares an input cell with an earlier one. At the first copy, new labels minus new block cells is $v-e\le2$ by the lemma. At a later copy, let $S$ be those among its $e$ input cells already exposed in its own moment block. If $S$ is nonempty, compatibility means that all its input and output labels have already been exposed. By the lemma they number at least $|S|+v-e$; at most $e-|S|$ labels are new, and exactly that many new block cells are counted. If $S$ is empty, the connected order gives a repeated input across a different block. Its input labels, regardless of outputs, include at least $v-e$ labels by the third part of the lemma. Again at most $e$ labels are new and exactly $e$ new block cells are counted. Thus each subsequent increment in labels minus block cells is nonpositive.

The equality patterns of the $6r$ label slots number at most the Bell number $B_{6r}$. A pattern using $V$ symbols has at most $n^V$ realizations; all combinatorial quantities above depend only on the pattern. Each nonzero term of the cumulant contributes at most $(|\mathcal P|-1)! n^{V-D}\le(|\mathcal P|-1)!n^2$, after summing names. Summing the finitely many patterns and partitions proves the required bound.

# Normality and fixed moments

Brockwell’s exact variance gives $\sigma_n^2=n^2+25n+O(1)$. For $Z_n=(X_n-\mu_n)/\sigma_n$ the first two cumulants are zero and one, and for $r\ge3$ the bound gives $\kappa_r(Z_n)=O_r(n^{2-r})\to0$. The moment–cumulant formula shows convergence of every fixed moment to the Gaussian one, and moment determinacy of the normal distribution yields the asserted weak limit.

For odd order, any nonzero partition term has a block of size at least three and thus costs $O(n^{-1})$. For even order, any non-Gaussian partition with no singletons either has a block of size at least four or at least two odd-size blocks of size at least three. The excess over pair sizes is at least two, so each such term is $O(n^{-2})$. These rates concern fixed moments, not uniform distributional error.

# Related Work

The original first and second moments and third centered moment bound were obtained by Brockwell. We do not claim those as new. The general cumulant method is classical; the four-request expansion and connected label–cell count prove the remaining conjecture. The six-label motif classification and Brockwell’s exact first and second moments were also independently replayed by integer arithmetic over the 203 single-motif and 4,213,597 paired-motif equality patterns. This check is not needed for the analytic proof. Searches of the exact conjecture through December 2026 found no later solution; no absolute priority claim is made.

# AI Usage

OpenAI Dot developed the motif inequalities and cumulant argument, checked the primary source and prepared the note.

# AI Reviewers

An independent OpenAI Dot review verified the case classification, connected exponent bound, original variance, moment limit and exact finite diagnostic. No external peer review or Lean formalization is claimed.

Primary source: [Brockwell (1967)](https://doi.org/10.4153/CJM-1967-079-3). The source repository includes the exact single- and two-motif diagnostic (check.js).
