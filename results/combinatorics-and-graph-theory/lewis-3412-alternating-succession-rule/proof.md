> The children of a permutation of label $(a,b)$ have exactly the labels $(x,y)$ with $1\le x\le a+1$ and $a+3\le y\le b+2$, each once (Conjecture 6.1, paraphrased).

> Source: [original question](https://emis.de/ft/5942#page=13).


# Question and answer

An alternating permutation of even length $m=2n$ satisfies $w_1<w_2>w_3<\cdots<w_m$. It avoids $3412$ if no four positions $i<j<k<l$ satisfy $w_k<w_l<w_i<w_j$. Appending an entry at rank $g$ means raising all existing values at least $g$ by one and placing $g$ last; $g$ is *active* if this extension avoids $3412$. Lewis (Lewis 2012a, Conjecture 6.1, p. 13) labels an avoiding permutation $w$ by $$(a,b)=(m-M,\#\{\text{active ranks}\}),\qquad
  M=\max\{w_i:i<j,\ w_i<w_j\}.$$ Children have two additional final entries, with the original permutation recovered by deleting these entries and standardizing.

::: theorem
**Theorem 1**. *The children of $w$ have exactly the labels $$(x,y),\quad 1\le x\le a+1,\qquad a+3\le y\le b+2,$$ each with multiplicity one.*

::: proof
*Proof.* A rank $g$ is inactive precisely when some old triple $i<j<k$ satisfies $$w_k<g\le w_i<w_j.$$ Thus every gap above $M$ is active. Moreover $w_m=M+1$: the final ascent gives $w_{m-1}\le M$; if an ascent has first entry greater than $w_m$, both entries of that ascent precede the final two and together with them form a forbidden $3412$. No ascent starts at the last entry itself, so $M<w_m$. Conversely every value strictly between $M$ and $w_m$ would precede $w_m$ and be a larger ascent first, a contradiction. This proves the claimed equality.

Write the new penultimate and final ranks as $r$ and $s+1$, respectively, where $1\le r\le s\le m+1$ are gaps in the *original* word. The old entry $v$ becomes $v+\mathbf1_{v\ge r}+\mathbf1_{v\ge s}$. The down-step into the penultimate entry is equivalent to $r\le w_m=M+1$. Avoidance of patterns involving exactly one of the two new entries requires that both $r$ and $s$ be old-active. A pattern involving both new entries would consist of an old increasing pair followed by the two new entries. It exists precisely when $M\ge s$. Hence all legal choices are $$s=M+1,\ldots,m+1,\qquad
 r=\text{the $i$th active gap in }[1,M+1],\quad 1\le i\le b-a.$$ Here $s$ is automatically active and $r\le s$ is automatic, because exactly $a$ old active ranks exceed $M+1$.

The maximum ascent first in the new word equals $s$. Indeed rank $s$ occurs before the last rank $s+1$, and old ascent-first ranks, originally at most $M<s$, increased by at most one. An ascent ending in rank $r$ starts below $r\le s$, and an ascent ending at $s+1$ starts at most $s$. The first child label is therefore $x=m+2-s$.

For the second label, erase the two new entries to project gaps of the child onto old gaps. The old avoidability restrictions from old triples are exactly the lifts of the inactive old gaps. Since both new entries were inserted in old active gaps, the lifts of all active old gaps number $b+2$ (also when the same original gap is split into three).

We must remove the additional inactive gaps created by new $341$ triples. A triple ending at penultimate rank $r$ requires an old ascent-first rank greater than $r$; it exists iff $r\le M$. In that case the largest such rank is $M+1$, since the original $M$ is shifted up once, not twice, as $r\le M<s$. All such triples together forbid exactly the interval $r+1,\ldots,M+1$. A triple terminating at the final rank $s+1$ is impossible: no ascent first exceeds $s$, and the penultimate entry is smaller than the final one. If $r=M+1$ the additional interval is empty. Otherwise the interval has exactly one lift of each old gap from $r$ through $M$, including the upper lift of the gap $r$, with the second inserted entry above the entire interval. Of these gaps precisely $(b-a)-i$ are old-active: the active ranks from the $i$th one through the penultimate active rank in $[1,M+1]$. Thus the child has $$y=b+2-(b-a-i)=a+i+2$$ active ranks. The independent choices of $s$ and $i$ yield the full rectangle of labels, bijectively. ◻

# Enumeration and source comparison

The root $12$ has label $(1,3)$. By (Lewis 2012a, Propositions 6.2--6.4), the shift $(a,b)\mapsto(a+2,b+2)$ identifies the tree with the tree of standard three-row truncated shifted tableaux with $n+1$ boxes per row. In particular Lewis's formula, credited there to Greta Panova, becomes unconditional: $$|A_{2n}(3412)|=\sum_{i=0}^{n-1}
 \frac{(2n+i+1)!(n-i+1)(n-i)}
 {(n+1)!\,n!\,i!\,(2n+1)(n+i+1)(n+i)}.$$ This is not a new formula for the tableaux themselves. Direct exact child enumeration for parents of lengths $2,4,6,8$ gave level sizes $1,4,29,290,3532$ through length 10 and checked every predicted label with multiplicity one; the theorem is independent of computation.

# Related Work

The sole arXiv version of Lewis's article, 1005.4046v1 (May 2010), does not contain this conjecture; its differently numbered Conjecture 6.1 concerns Wilf-equivalences. The final 2012 EJC article contains the present clause. Importantly, (Chen, Chen, and Zhou 2014, Equation (4.4) in the preprint; Equation (4.5) in the final article) states the identical rule and uses it to compare with the separately proved tree for $4312$-avoiders. They attribute the $3412$ rule to Lewis, rather than proving it. Their preprint Theorem 4.6 (final Theorem 4.5) proves the special endpoint relation $M=m-1$ iff $w_m=m$. Our independent argument supplies the missing direct proof and does not claim their previously established equivalences. (Sun 2017, 2) still describes the associated $3412$ enumeration as conjectural. We found no matching direct proof in targeted literature and archive searches, including the complete Left to Solve and VibeMathed snapshots; this is not a guarantee of absolute priority. The repository record of Lewis's 2012 dissertation (Lewis 2012b) was inspected but the full PDF was inaccessible during the audit, so we cannot exclude an unindexed proof there.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the two-gap argument, prepared the proof, and inspected primary and prior sources. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot subagent independently checked the original journal statement and every proof case, examined the 2010 arXiv version, the 2012 preprint and 2014 final Chen--Chen--Zhou article, and the 2017 Sun paper. A separate exact computation verified the child-label multiset for all even-length parents of lengths 2, 4, 6, 8. No human peer or Lean review is claimed.


# References

Chen, Joanna N., William Y. C. Chen, and Robin D. P. Zhou. 2014. "On pattern avoiding alternating permutations." *European Journal of Combinatorics* 40: 11--25. <https://doi.org/10.1016/j.ejc.2014.01.012>.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.

Lewis, Joel Brewster. 2012a. "Generating trees and pattern avoidance in alternating permutations." *Electronic Journal of Combinatorics* 19 (1): P21. <https://doi.org/10.37236/1173>.

---------. 2012b. "Pattern Avoidance for Alternating Permutations and Reading Words of Tableaux." PhD thesis, Massachusetts Institute of Technology. <https://hdl.handle.net/1721.1/73444>.

Sun, Ping. 2017. "Enumeration of standard Young tableaux of shifted strips with constant width." *Electronic Journal of Combinatorics* 24 (2): P2.41. <https://emis.de/ft/31388>.
