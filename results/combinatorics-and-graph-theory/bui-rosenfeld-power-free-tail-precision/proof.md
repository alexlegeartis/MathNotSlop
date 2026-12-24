-2.8ex -0.8ex -.2ex 1.45ex .2exQuestions and theorem Fix $\beta>1$ and
choose strict $\beta$-free words (forbid exponent at least $\beta$) or
$\beta^+$-free words (forbid exponent greater than $\beta$). For period
$p\ge1$ define the least forbidden tail length
$$t(p)=\begin{cases}\lceil(\beta-1)p\rceil,&\beta\text{-free},\\
 \lfloor(\beta-1)p\rfloor+1,&\beta^+\text{-free}.
 \end{cases}$$ A minimal forbidden factor of period $p$ is a
length-$p+t(p)$ word with that period. No least-period condition is
needed. Let $c_l=|\{p:t(p)=l\}|$, uniformly bounded for fixed $\beta$.
Denote the full language growth rate on $m$ letters by $\alpha(m)$ and
the rate obtained by rejecting only factors with $t(p)\le R$ by
$\lambda_R(m)$. Growth limits exist by submultiplicativity. The
conclusion of Bui--Rosenfeld [@br Section 3] asks about the precision
for arbitrary fixed $\beta$ and the dependence on the tail cutoff.

::: theorem
**Theorem 1**. *For either convention and every fixed $\beta>1$,
$$\alpha(m)=m-c_1-c_2/m+O(m^{-2}).$$ For any fixed integer $R\ge1$, put
$l_*=\min\{l>R:c_l>0\}$. Then
$$\lambda_R(m)-\alpha(m)=c_{l_*}m^{1-l_*}+O(m^{-l_*}).$$ In particular
the truncation has error $O(m^{-R})$, sharp in order whenever
$c_{R+1}>0$. The growth rate has a full asymptotic expansion in integer
powers of $1/m$ with integer coefficients, each computable from a finite
truncation.*
:::

This is fixed-$\beta$ asymptotics; no uniformity as $\beta\downarrow1$
or cutoff grows with alphabet size is claimed.

-2.8ex -0.8ex -.2ex 1.45ex .2exTruncated automaton For fixed $R$, take
$H\ge1$ to be the maximum of one and the largest forbidden minimal
length minus one in the truncated language. States are equality patterns
of valid length-$H$ suffixes, independent of $m$ sufficiently large. A
new symbol not present in the current suffix has $m-d$ choices, where
$d\le H$ is its number of distinct letters; each existing letter gives
one possible transition if allowed. Every fresh-symbol transition is
valid. After $H$ fresh transitions the state is all-distinct, $e$. Any
valid state is reachable by appending its representative on letters
disjoint from the previous suffix: a forbidden repetition straddling the
boundary requires an equality crossing that boundary, since the
intervals joining positions $j$ and $j+p$ cover every cut in a
length-$p+t(p)$ factor. For $m\ge2H$ this proves irreducibility.

Let $\lambda=\lambda_R$ be the Perron eigenvalue, and normalize the
positive right eigenvector $x$ by $\max x=1$. Row sums give
$m-H\le\lambda\le m$. From a maximizing state, at least $(m-H)^H$ paths
of length $H$ reach $e$ by fresh transitions, and all paths number at
most $m^H$. Therefore $$\lambda^H\le m^H-(m-H)^H(1-x_e).$$ It follows
that $x_e=1-O(m^{-1})$. Moreover $x_s\ge(m-H)^H x_e/\lambda^H$ for every
state $s$. Thus all weights are uniformly $1+O(m^{-1})$. Define the
weight of shorter valid prefixes by the total weight of their length-$H$
extensions divided by $\lambda^{H-j}$ for prefix length $j$. The same
bounds hold, and the one-step sum of weights equals $\lambda$ times the
previous weight for every truncated-valid prefix. The probability of a
particular valid extension of length $L$ in the Perron transition
measure equals $x_{\rm end}/(\lambda^Lx_{\rm start})$, hence is
$m^{-L}(1+O(m^{-1}))$ uniformly for fixed $L$.

-2.8ex -0.8ex -.2ex 1.45ex .2exLower bound for the complete language
Write $b_N$ for the total Perron weight of full-valid words of length
$N$. Every invalid extension of a full-valid prefix by a truncated-valid
symbol has a minimal forbidden suffix of some period $p$ with tail
$l=t(p)\ge l_*$. Given the prefix of length $N-l$, the last $l$ letters
are forced by recursive periodic copying, including when $l>p$. Their
weights relative to the prefix are at most $1+O(m^{-1})$. As in the
suffix method of Rosenfeld [@rosenfeld], this gives
$$b_N\ge\lambda b_{N-1}-(1+C/m)\sum_{l\ge l_*} c_l b_{N-l},$$ with
negative indices omitted. Set $q=\lambda-c_{l_*}m^{1-l_*}-A m^{-l_*}$
with sufficiently large constant $A$. Since $q=m+O(1)$ and the $c_l$ are
bounded, $$(1+C/m)\sum_{l\ge l_*}c_lq^{1-l}
 =c_{l_*}m^{1-l_*}+O(m^{-l_*})\le\lambda-q.$$ Induction gives
$b_N\ge q b_{N-1}$, because prior ratios imply
$b_{N-l}\le q^{1-l}b_{N-1}$. Uniformly bounded weights yield
$\alpha\ge q$.

-2.8ex -0.8ex -.2ex 1.45ex .2exUpper bound by rare forbidden windows For
each fixed period $p$ with $t(p)=l_*$, a minimal forbidden window
imposes exactly $l_*$ independent equalities among its $p+l_*$
positions, leaving $p$ free classes. Given any truncated-valid past, its
probability when entirely in the future is $m^{-l_*}(1+O(m^{-1}))$. For
the upper bound count at most $m^p$ words and use the Perron probability
above. For the lower bound choose $p$ distinct letters disjoint from the
past suffix and repeat them periodically. There are $m^p(1+O(m^{-1}))$
choices. Such a block is truncated-valid: every repetition inside it has
period a positive multiple of $p$, and hence forbidden tail at least
$t(p)>R$. Disjoint letters at the boundary exclude crossing factors.

Distinct overlapping minimal windows of tail $l_*$ impose distinct
equivalence relations even when embedded in their union: the first and
last positions in a window are nontrivial equality vertices, so its
endpoints are determined by the relation; equal endpoints and equal tail
imply the same period. Combining two distinct relations of rank $l_*$
has rank at least $l_*+1$. Their joint probability is therefore
$O(m^{-l_*-1})$ by counting free assignments over the bounded union
length. Disjoint windows have joint probability $O(m^{-2l_*})$ using
successive conditioning.

Consider a block of $B=m$ future letters. There are $Bc_{l_*}+O(1)$
wholly contained windows, $O(B)$ overlapping pairs and $O(B^2)$ disjoint
pairs. Uniform conditional Bonferroni yields
$$\Pr(\text{a forbidden window}\mid\text{past})
 \ge Bc_{l_*} m^{-l_*}-O(Bm^{-l_*-1}),$$ since $l_*\ge2$. The same bound
applies to every full-valid past because the extension measure uses the
truncated Perron transition. Hence the weighted count of full-valid
extensions across $B$ new letters is at most
$\lambda^B(1-Bc_{l_*}m^{-l_*}+O(Bm^{-l_*-1}))$ times the past weight.
Iterate blocks and take $B$th roots, yielding
$\alpha\le\lambda-c_{l_*}m^{1-l_*}+O(m^{-l_*})$. This matches the lower
bound.

For $R=1$, the periods with tail one are exactly $1,\ldots,c_1$ and
$\lambda_1=m-c_1$. If $c_2>0$ the theorem gives the first-order
correction, and if $c_2=0$ the error is $O(m^{-2})$. This proves the
first assertion.

-2.8ex -0.8ex -.2ex 1.45ex .2exAll orders For a fixed cutoff the
transition matrix is $T_R(m)=mF+D$ with integer matrices. The
fresh-symbol transition matrix $F$ has exactly one nonzero entry per
row, equal to one, and $F^H$ maps every state to the all-distinct state
$e$. Thus its characteristic polynomial is $y^{s-1}(y-1)$, with
derivative one at $y=1$. The simple root $y$ of $\det(yI-F-zD)$ near one
is analytic for small $z$ by the implicit function theorem. Its Taylor
coefficients are integers recursively, since the characteristic
polynomial has integer coefficients and the coefficient of the next
unknown is one. For $z=1/m$ this branch is $\lambda_R(m)/m$. Taking
$R=J+1$ determines the complete expansion through $m^{-J}$ with error
$O(m^{-J-1})$. Increasing the cutoff agrees by uniqueness of asymptotic
coefficients. No convergence of the entire formal expansion is claimed.

#### Scope.

Bui and Rosenfeld's Theorem 4 already settles Shur's critical-exponent
conjecture and Rosenfeld's earlier work supplies the lower-bound
mechanism. Our weighted version and rare-event bound answer the two
explicit 2025 follow-up questions, including skipped occupied tail
lengths for large fixed $\beta$. A targeted priority search found no
exact later resolution. No claim on Dejean's varying threshold is made.

#### AI Usage.

OpenAI Dot developed the weighted and probabilistic proof.

#### AI Reviewers.

Independent mathematical and primary-source review checked the stated
questions, automaton reachability, near-constant weights, minimal suffix
deletion and rare-event rank bounds.
