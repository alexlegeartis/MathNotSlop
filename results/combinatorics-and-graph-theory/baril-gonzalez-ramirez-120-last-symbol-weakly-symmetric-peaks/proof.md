::: slopquestion
We leave open the question of finding a constructive bijection.
:::

# Result and the necessary offset

For each $n\ge1$, we construct a bijection from $120$-avoiding Catalan words of length $n$ and last symbol $k$ to non-decreasing Dyck paths of semilength $n$ with exactly $k+1$ weakly symmetric peaks. The shift is forced: the one-letter word $0$ has last symbol zero, while every nonempty path has a weakly symmetric final peak. Theorem 4.1 of Elizalde--Flórez--Ramírez [@elizalde2021symmetric] gives precisely $yH_{120}(x,y)$, where $H_{120}$ is the generating function of Baril--González--Ramírez, Theorem 4.7. Both enumerations are prior.

# Word decomposition

A Catalan word starts with zero, has nonnegative letters and satisfies $w_{i+1}\le w_i+1$. Avoidance of $120$ means absence of three indices $i<j<\ell$ with $w_\ell<w_i<w_j$. Write $\mathcal C$ for the nonempty avoiders. Every member uniquely has one of the forms $$0,\qquad 0v,\qquad 0(v+1),\qquad 01^a v\quad(a\ge1),$$ where $v\in\mathcal C$, and $v+1$ increments every letter. Indeed, if there is another zero, examine the first return to zero. A positive letter at least two in the preceding block would have an earlier one and a later zero, forming $120$. Thus that block consists solely of ones; immediate return gives the second case. If there is no return, the word is the first or third form.

Conversely, prefixing zero or incrementing and prefixing zero introduces no new forbidden pattern. In the fourth case a crossing $120$ would have its first letter equal to a prefix one, its second higher letter and third zero both in $v$. By the Catalan increment rule that higher letter has an earlier one within $v$, contradicting avoidance there. Thus all four forms are valid. Only the third form changes the last symbol, increasing it by one.

# The map

Write the successive maximal runs of a nonempty Dyck path as $$Q=U^{a_1}D^{b_1}\cdots U^{a_r}D^{b_r},\qquad a_i,b_i\ge1.$$ Non-decreasing internal valley heights are equivalent to $a_i\ge b_i$ for $i<r$ and equal total numbers of up and down steps. The first comparison with height zero follows from nonnegativity. The final run satisfies $b_r=a_r+\sum_{i<r}(a_i-b_i)\ge a_r$. A weakly symmetric peak has $a_i\le b_i$, hence precisely the nonterminal equal-run peaks and the final peak are weakly symmetric. Call a nonterminal peak with $a_i>b_i$ strict.

Set $F(0)=UD$. For the remaining word forms let $Q=F(v)$.

1.  For $0v$, if the first peak of $Q$ is weak, it necessarily has equal runs (including the single-peak case), so increase both its run lengths by one. If it is strict, increase its up-run and the final down-run by one.

2.  For $0(v+1)$, put $F(0(v+1))=UDQ$.

3.  For $01^av$, put $F(01^av)=U^{a+1}D^a QD$.

In the first case, one up/down pair is added without changing the weak peak count. In the second, one weak peak is added. In the third, $a+1$ up/down pairs and one strict peak are added: $Q$ is translated one unit upwards and its final down-run absorbs the extra descent. In every case the path remains valid and has non-decreasing valleys. By induction the semilength is the word length and the weak peak count is the last symbol plus one.

# The inverse

Take the first maximal runs $(A,B)$. If the path is just $UD$, return $0$. Otherwise:

1.  If the first peak is weak with $A=B\ge2$, decrease both lengths by one. If strict with $A-B\ge2$, decrease its up-run and final down-run by one. Recurse on the resulting $Q$, returning $0v$. In the strict case the final down-run excess was at least two and its decrease preserves validity.

2.  If the first peak is weak with $A=B=1$ and nonterminal, delete the leading $UD$, recurse and return $0(v+1)$.

3.  Otherwise the first peak is strict with $A=B+1$. Delete $U^AD^B$ and the last $D$. The remaining nonempty path $Q$ retains nonnegative nonterminal gaps; its final excess decreases by one and is nonnegative. Recurse and return $01^Bv$.

These cases are disjoint, exhaustive, and reverse precisely the corresponding forward operations. Thus the procedure is an explicit structural bijection.

For example, $010=01(0)$ maps to $UUDUDD$, so $0121=0(010+1)$ maps to $UDUUDUDD$, with two weak peaks. Also $0010=0(010)$ maps to $UUUDUDDD$, with one weak peak.

# Related work and scope

The equal generating functions and associated triangle A105306 are established results; our contribution is the explicit reversible map, not a new enumeration. The path-side parameter in the source prose needs the shift explained above. Searches of the project main index, LTS, VibeMathed, Eve and targeted literature and archives did not surface an exact prior for this map, but do not establish absolute novelty.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the first-peak gap map and explicit inverse, compared the two source enumerations, and screened priority. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent root-agent mathematical review passed the four word cases, crossing avoidance, run conditions, statistic offset and inverse. No human or Lean review.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
