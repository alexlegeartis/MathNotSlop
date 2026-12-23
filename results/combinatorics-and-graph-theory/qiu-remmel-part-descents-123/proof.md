# The question

Qiu and Remmel leave open $\mathrm{WOP}^{\mathrm{pdes}}_{123}(x,y,t)$ in
(Qiu and Remmel 2018, sec. 7), repeated in (Qiu and Remmel 2019, sec. 6,
p. 488). For an ordered partition $B_1/\cdots/B_k$ of $[n]$, its word
lists the elements of each block in *increasing* order. It word-avoids
$123$ if this word avoids an increasing triple. The statistic
$\mathrm{pdes}$ counts $i$ such that $\min B_i>\max B_{i+1}$. The
variables $x,y,t$ mark blocks, part descents and elements, respectively.
We retain precisely this convention; the decreasing-block transformation
used for the different $321$ case in (Qiu and Remmel 2019) is not being
applied here.

# The excursion bijection

In a $123$-avoiding permutation, write $A_1,\ldots,A_r$ for its
left-to-right minima and $B_1,\ldots,B_s$ for its other entries, both
listed in their positional order. Both lists decrease: a rising pair of
$B$ entries together with an earlier smaller entry for the first $B$
would give a $123$. Let $a_i$ be the number of $B$ values greater than
$A_i$, and $b_i$ the number of $B$ entries preceding $A_i$. Put
$a_0=b_1=0$ and $b_{r+1}=s$. Both sequences are nondecreasing, $a_r=s$
because $A_r=1$, and $b_{i+1}\le a_i$ because the $B$ entries lying
before the next $A$ all exceed $A_i$. Form
$$\prod_{i=1}^r U^{a_i-a_{i-1}}H D^{b_{i+1}-b_i}.$$ Here $U,H,D$ are up,
horizontal and down steps. The path is a Motzkin excursion with no
consecutive $UD$, and its height at the $i$th $H$ is $h_i=a_i-b_i$.
Steps $H,D$ emit types $A,B$ in their positional order, and $U$ is
invisible.

Conversely, every nonempty such excursion breaks uniquely into runs of
this form: before its first $H$ there can only be $U$ steps, between two
$H$ steps the form is $D^*U^*$, and after the final $H$ there can only
be $D$ steps. The height conditions recover the inequalities above. To
reconstruct the values, assign ranks in decreasing value order to the
type sequence $B^{a_1} A_1 B^{a_2-a_1} A_2\cdots B^{a_r-a_{r-1}} A_r$,
and place them in the positional order emitted by the path. The $A$
entries are new minima, since earlier $B$ entries have indices at most
$b_i\le a_i$. A $B$ emitted in the $i$th run has index at most
$b_{i+1}\le a_i$, so is larger than $A_i$ and is not a new minimum. The
permutation, being the union of two decreasing subsequences, avoids
$123$. Empty objects correspond.

The only adjacent rises in the emitted word are $AB$ pairs (the $B$ is
necessarily in the preceding $A$’s own run). Hence the possible
increasing blocks are singleton $A$, singleton $B$, and dimer $AB$:
increasing blocks of length at least three are forbidden. For an earlier
$A_i$ and a later $B_j$ the comparison $A_i>B_j$ holds exactly when
$j-b_i>h_i$.

# The weighting rule

Classify a completed block as type $B$ if it is a singleton $B$. For the
other blocks call the type $G$ if it is a singleton $A$ emitted at
height 0, or an $AB$ dimer whose $A$ was emitted at height 1. Call it
$N$ otherwise. A new singleton $A$ gives a part descent after any
completed block. A new singleton $B$ gives one only after type $B$: if
the preceding block has minimum $A$, this $B$ is still in that $A$’s run
and exceeds it. A new $AB$ dimer gives one exactly after type $B$ or
$G$. In fact, its $B$ is smaller than any preceding $B$, and in the
other cases it is the first $B$ after a preceding singleton $A$, or
second after the $A$ of a preceding dimer. The comparison above gives
the height tests $0$ and $1$, respectively; in the latter case the first
$B$ already requires height at least one. There is no part descent at
the start.

Put the six states in order $S,C_B,C_G,C_N,O_G,O_N$, where $S$ is the
initial state, $C$ means the indicated type of completed block, and $O$
means an open dimer of the indicated type. The following specify
row-to-column matrices $H_h,D$; unspecified entries are zero.

- At an $H$ of height $h$, from $S$ or any $C$ one may complete a
  singleton, reaching $C_G$ for $h=0$ and $C_N$ otherwise, with weight
  $tx$, times $y$ unless departing $S$.

- Instead one may open a dimer at an $H$ only for $h\ge1$, reaching
  $O_G$ for $h=1$ and $O_N$ otherwise, with weight $t$, times $y$ if
  departing $C_B$ or $C_G$. At height zero no $B$ can immediately follow
  this $A$.

- A $D$ from $S$ or any $C$ reaches $C_B$ with weight $tx$, times $y$ if
  departing $C_B$. A $D$ from $O_G$ or $O_N$ closes the dimer to $C_G$
  or $C_N$, respectively, with weight $tx$.

An invisible $U$ has identity weight. No $H$ is allowed from an open
state. Start at $S$ and accept $S$ or any $C$ state.

# Exact generating function

Let $E_h$ be the matrix sum of no-$UD$ excursions above absolute level
$h$, returning to $h$. A nonempty excursion begins either with $H$, or
with an up-arch whose inside excursion must be nonempty; the latter
condition excludes $UD$. Other cuts cannot create $UD$ because a
nonempty excursion starts with $U$ or $H$ and ends with $D$ or $H$. Thus
$$E_h=I+H_hE_h+(E_{h+1}-I)DE_h.$$ Only heights $0,1,\ge2$ are
distinguished, so $E_h=E_2$ for all $h\ge2$. The equation at $2$ is one
quadratic matrix equation, and the equations at $h=1,0$ then give
$E_h=[I-H_h-(E_{h+1}-I)D]^{-1}$. The answer is
$$\boxed{\mathrm{WOP}^{\mathrm{pdes}}_{123}(x,y,t)
   =(E_0)_{S,S}+(E_0)_{S,C_B}+(E_0)_{S,C_G}+(E_0)_{S,C_N}.}$$ In
particular, writing $E_h=\sum_{n\ge0} E_{h,n}t^n$, $H_h=tH_h^0$ and
$D=tD^0$, the solution is unique and computed by $E_{h,0}=I$ and
$$E_{h,n}=H_h^0 E_{h,n-1}
  +\sum_{i=1}^{n-1}E_{\min(h+1,2),i}D^0 E_{h,n-1-i}
  \qquad(h=0,1,2;\ n\ge1).$$ All terms use smaller degrees. Formal sums
are finite in each degree because there are at most as many invisible up
steps as emissions. The entries of $E_2$ are algebraic by the polynomial
implicit-function criterion: the Jacobian in the unknown entries at
$(t,E_2)=(0,I)$ is the identity. The remaining inverses and boxed sum
are therefore algebraic as well. The first terms are
$1+xt+[x+x^2(1+y)]t^2+[2x^2(1+y)+x^3(4y+y^2)]t^3$.

#### Scope.

The result is a fixed-size trivariate algebraic specification and
recurrence for the original part-descent question, not a claim about a
minimal scalar equation, the previously known unweighted enumeration,
the separate fixed-profile $321$ question, or parking functions.

# AI Usage

OpenAI Dot located the source, developed the excursion encoding and the
six-state recurrence, and drafted this note.

# AI Reviewers

An independent OpenAI Dot review checked the original convention and
scope, the no-$UD$ bijection, the boundary comparisons and the algebraic
recurrence. Independent direct enumeration of words and cuts was
compared with the recurrence through degree 10 as a check; the proof
does not depend on that comparison.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-qiu2018" class="csl-entry">

Qiu, Dun, and Jeffrey Remmel. 2018. “Patterns in Words of Ordered Set
Partitions.” <https://arxiv.org/pdf/1804.07087v1>.

</div>

<div id="ref-qiu2019" class="csl-entry">

———. 2019. “Patterns in Words of Ordered Set Partitions.” *Journal of
Combinatorics* 10 (3): 433–90.
<https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2019/0010/0003/JOC-2019-0010-0003-a002.pdf>.

</div>

</div>
