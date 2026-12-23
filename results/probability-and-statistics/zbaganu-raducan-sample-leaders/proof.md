# Four questions about extrema

Write $a=\liminf_n a_n$, $b=\liminf_n b_n$, $c=\liminf_n c_n$. A greatest element dominates all observations. At CAIM 2021, Zbăganu asked (Zbăganu 2021, A1, p. 9):

> *If $\Omega$ has both the minimum and the leader property, does it have the order property?*

In these terms the question is whether $a,b>0$ imply $c>0$. Răducan and Zbăganu later reported that they could not find examples with $c\ne ab$ (Răducan and Zbăganu 2022, sec. 6). We prove $c\ge ab$ and show that it can be strict. Finally, two conjectures in (Răducan et al. 2022, sec. 3) concern the separate issue of independent coordinates.

# A lower bound that allows ties



**Theorem 1**. *For every Borel probability law on $\mathbb R^d$ and $n\ge3$, $$c_n\ \ge\ (1-1/n)a_nb_n-\frac{16n(n-1)}{(n-2)^3}.$$ In particular $c\ge ab$.*





*Proof.* Mark each observation independently by a uniform number in $(0,1)$. Write $(x,u)\preceq(y,v)$ when $x\le y$ componentwise with $x\ne y$, or when $x=y$ and $u\le v$. Marking preserves the existence of extrema while making each extremal index unique. For independent marked observations $X,Y,Z$ put $p(y)=\mathbb P(Z\preceq y)$, $q(x)=\mathbb P(x\preceq Z)$ and $h(x,y)=\mathbb P(x\preceq Z\preceq y)$; here $x,y$ denote marked points. Set $p=p(Y)$ and $q=q(X)$, which are independent. Distinguishing the extremal indices gives $$(j+1)\mathbb Ep^j=a_{j+1}\le1,\qquad
 (j+1)\mathbb Eq^j=b_{j+1}\le1,\qquad
 c_n=n(n-1)\mathbb Eh(X,Y)^{n-2}.$$ The two marked endpoints must be distinct indices; if they are unordered then $h=0$. Inclusion–exclusion gives $h\ge[pq-(1-p)(1-q)]_+$. For $k=n-2$ the tangent inequality for $s\mapsto(s_+)^k$ gives $$h^k\ge p^kq^k-k(1-p)p^{k-1}(1-q)q^{k-1}.$$ For the main term use $\mathbb Ep^k\ge a_n/n$ and $\mathbb Eq^k\ge b_n/n$. To bound the error set $m=\lfloor(n-3)/2\rfloor$ and $\ell=n-3-m$. The geometric sum yields $(1-s)s^m\le1/(m+1)$ for $s\in[0,1]$. Thus $$\mathbb E(1-p)p^{n-3}\le\frac{\mathbb Ep^\ell}{m+1}
 \le\frac{1}{(m+1)(\ell+1)}\le\frac{4}{(n-2)^2}.$$ Use the same bound for $q$ and multiply by $n(n-1)k$. Taking lower limits proves the last assertion. ◻



# Three line segments break the product identity

Choose a type $A,B,C$ uniformly, independently of $r$ uniform on $(0,1/4)$. Give the respective types the values $$A=(1-r,1-r),\qquad B=(r,r),\qquad C=(1-r,r).$$ This law is the image of a uniform variable under a bounded measurable injection: parametrize the three segments on open thirds and assign the finitely many remaining parameter values distinct unused points. With probability tending to one all types occur. Conditional on this event, the three within-type minimum radii $r_A,r_B,r_C$ are exchangeable and pairwise distinct. A greatest observation must be the $A$ with radius $r_A$ and exists precisely if $r_A<r_C$. A least observation must be the $B$ with radius $r_B$ and exists precisely if $r_B<r_C$. Both exist precisely when $r_C$ ranks last. Consequently the three ordinary limits are $1/2,1/2,1/3$, and $c-ab=1/12$.

# Independent coordinates

Call an atom at the essential supremum of a real law a *top atom*. An unbounded-above law has no top atom.



**Theorem 2**. *For a finite product of independent real laws, $a>0$ if and only if all but at most one marginal have a top atom.*





*Proof.* Choose the first index attaining the maximum of the exceptional coordinate (use any one coordinate if all have top atoms). Independently of this choice, the remaining coordinates at that index simultaneously hit their top atoms with a fixed positive probability. The resulting observation is greatest.

Conversely, let two coordinates $X,Y$ have no top atoms. Take thresholds $t_j$ so $\tau_j=\mathbb P(X>t_j)>0$ decreases to zero. Fix $K>0$ and take $n_j=\lceil K/\tau_j\rceil$. Unless all $X_i\le t_j$, a greatest observation must satisfy $X_i>t_j$ and $Y_i=\max_k Y_k$. Hence for $n=n_j$, by independence and a union bound, $$a_n\le (1-\tau_j)^n+n\tau_j\,\mathbb EF_Y(Y_1)^{n-1}.$$ Here $F_Y(Y_1)<1$ almost surely, even for discrete laws, since $Y$ has no top atom. Dominated convergence gives $a\le e^{-K}$. Let $K$ tend to infinity. ◻



The same maximum-index argument applies to a whole independent vector block with a greatest support atom of mass $p$: $a_n\ge p$ for every $n$. This proves Conjecture 1 of (Răducan et al. 2022), where the block has finite support with a greatest point. Conjecture 2 there is phrased using two infinite supports. For the unbounded positive-integer supports studied directly after the conjecture, the theorem proves $a=0$ without restrictions on successive mass ratios. It does not assert $a_n\to0$. On a literal reading, infinite supports alone do not suffice: let both factors assign mass $1/2$ to $1$ and the remaining mass to infinitely many points below $1$. Then the joint atom $(1,1)$ is present with probability tending to one.

# Related Work

Răducan and collaborators obtain moment expressions and prove special cases for discrete or continuous independent factors (Răducan et al. 2022). The later paper treats images of an interval and gives separate tests for leader and order properties (Răducan and Zbăganu 2022). We use the extremal-index moment method; the new steps are the two-sided lower estimate, the strict example, and the arbitrary-marginal threshold argument.

# AI Usage

OpenAI Dot developed the marked-order estimate, the three-segment example and the product-law characterization, checked the original formulations, and drafted this note.

# AI Reviewers

A separate OpenAI Dot reviewer checked preservation of extrema by marking, the moment remainder, the conditional ranks of the three segment minima, and the distinction between unbounded and merely infinite supports. No human or proof-assistant verification is claimed.





Răducan, Anişoara Maria, Constanţa Zoie Rădulescu, Marius Rădulescu, and Gheorghiţă Zbăganu. 2022. “On the Probability of Finding Extremes in a Random Set.” *Mathematics* 10 (10): 1623. <https://doi.org/10.3390/math10101623>.





Răducan, Anişoara Maria, and Gheorghiţă Zbăganu. 2022. “The Leader Property in Quasi Unidimensional Cases.” *Mathematics* 10 (22): 4199. <https://doi.org/10.3390/math10224199>.





Zbăganu, Gheorghiţă. 2021. “Mathematics of Inequality: In Social Sciences, Economy and More.” In *Conference on Applied and Industrial Mathematics, CAIM 2021, Book of Abstracts*. <https://www.romai.ro/caim_conf/Caim21/web/file/zbaganu_caim_21.pdf>.




