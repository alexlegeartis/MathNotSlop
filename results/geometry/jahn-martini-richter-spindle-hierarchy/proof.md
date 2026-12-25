# Every consecutive spindle-convexity level is distinct

Original question: [Jahn–Martini–Richter (2016/2017), Section 8.1](https://msp.org/pjm/2017/289-2/pjm-v289-n2-p02-p.pdf#page=29).

## The historical question

For a norm unit ball $B$, the ball hull $\operatorname{bh}_B(F)$ is the intersection of all translates of $B$ containing $F$, or the entire space if none exist. A set $S$ is $k$-spindle convex if $\operatorname{bh}_B(F)\subset S$ for every subset $F\subset S$ of at most $k$ points. In Section 8.1, p. 313 of (2016/2017), the authors ask whether each consecutive pair of such notions can differ in some Minkowski space. Earlier examples of ordinary spindle but not ball convexity are credited there; these do not resolve every consecutive pair.

#### Theorem.

For every $k\ge2$ there is a norm on $\mathbb R^{k+1}$ and a compact full-dimensional simplex that is $k$-spindle convex but not $(k+1)$-spindle convex.

<div class="proof">

*Proof.* Put $n=k+1$, $r=(k-1)/k$ and define $$B=\{z: |z_i|\le r\ \forall i,\ |\textstyle\sum_i z_i|\le r\},\quad
 S=\{x: x_i\ge0\ \forall i,\ \textstyle\sum_i x_i\le1\}.$$ The centrally symmetric bounded convex body $B$ has nonempty interior and is thus a norm unit ball; $S=\operatorname{conv}(0,e_1,\ldots,e_n)$.

For nonempty $F\subset S$, $|F|=m\le k$, let $M_i=\max_F x_i$, $m_i=\min_F x_i$, $M=\max_F\sum_i x_i$, $m_0=\min_F\sum_i x_i$. The centers of translates containing $F$ satisfy exactly $$M_i-r\le y_i\le m_i+r,\qquad M-r\le\sum_i y_i\le m_0+r.$$ Both the coordinate intervals and the sum interval are nonempty because ranges are at most one while $2r\ge1$. Moreover $$\sum_i M_i\le m,\qquad \sum_i M_i-m_0\le m-1$$ by summing over all the points of $F$, and then omitting one point minimizing $\sum_i x_i$ in the second bound.

For the upper facet of $S$, impose $\sum_i y_i=1-r$. Over the coordinate intervals the available sums form a closed interval with lower endpoint $\sum_i M_i-nr\le k-nr=1-r$ and upper endpoint $\sum_i m_i+nr\ge1-r$. Also $M-r\le1-r\le m_0+r$. Thus a covering translate contained in $\sum_i x_i\le1$ exists.

For the lower facet $x_i\ge0$, impose $y_i=r$, which lies in its coordinate interval since $M_i\le1\le2r$ and $m_i\ge0$. The attainable sums over the remaining coordinate intervals have endpoints $$L=\sum_{j\ne i}M_j-(n-2)r,\qquad U=\sum_{j\ne i}m_j+nr .$$ Then $L\le m_0+(k-1)-(n-2)r=m_0+r$ and $U\ge nr\ge M-r$. Consequently one can choose a sum in $[M-r,m_0+r]$ and thus a covering translate contained in $x_i\ge0$. The ball hull of $F$ is in all these facet halfspaces, hence in $S$. This proves $k$-spindle convexity.

Now take $F_0=\{e_1,\ldots,e_n\}$. Every covering center satisfies $1-r\le y_i\le r$ and $1-r\le\sum_i y_i\le1+r$, in particular $\sum_i y_i\ge n(1-r)=2-r$. There exists such a center, for example $y_i=1-r$ for all $i$, since $2-r\le1+r$. Put $z=e_1+e_2$. Every coordinate of $z$ is zero or one, so $|z_i-y_i|\le r$ for every covering center. Also $2-\sum_i y_i\in[1-r,r]\subset[-r,r]$. Hence $z$ belongs to every translate containing $F_0$. But $z\notin S$, proving failure of $(k+1)$-spindle convexity. ◻

</div>

The construction includes $k=2$ with $r=1/2$. It resolves the separately worded last question of Section 8.1, not the finite-arity equivalence question for a fixed arbitrary norm, nor an optimal dimension claim.

## AI Usage

OpenAI Dot selected and screened the historical question and developed the explicit rational norm and facet-wise covering construction.

## AI Reviewers

The root independently checked the original definition and question, interval bounds, covering-center existence and the adjacent-level witness. No human peer review or formal verification is claimed.

Bibliographic details and citations are in the [TeX source](note.tex) and [references](refs.bib).
