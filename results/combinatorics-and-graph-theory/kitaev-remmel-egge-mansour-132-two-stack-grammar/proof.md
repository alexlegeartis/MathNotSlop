# The two questions

Kitaev and Remmel (Kitaev and Remmel 2010, Problem 7, p. 151) (Problem 4
in (Kitaev and Remmel 2009, PDF p. 16)) ask for a bijection from words
of length $n$ over $\{1,2,3\}$ with no adjacent rise by one and no rise
by two at distance two, to two-stack-sortable $132$-avoiders with
exactly one $123$. Their sentence does not specify the permutation
length. The cited counts on the two sides are $F_{n+5}-n-4$ and
$F_{N+2}-N-1$, so the intended shift is $N=n+3$. A length-preserving
interpretation is already false at $n=1$. We give the explicit
bijection, not a new enumeration.

Egge and Mansour (Egge and Mansour 2002; Egge and Mansour 2004, sec. 5,
item 1) ask for the generating function for two-stack-sortable
permutations avoiding $132$, $123\cdots d$, and $2134\cdots d$, for
every $d\ge2$, anticipating a Fibonacci-series formula. We give that
formula and an unequal-length version.

# The common maximum decomposition

The deterministic stack-sort map satisfies $s(LNR)=s(L)s(R)N$ at the
largest entry $N$. Two-stack-sortability means $s(\pi)$ avoids $231$. In
a $132$-avoiding permutation all $L$ entries exceed all $R$ entries. If
$R$ is nonempty and $|L|\ge2$, a rising pair ending in the last entry of
$s(L)$ followed by any entry of $s(R)$ forms a $231$. Conversely there
is no mixed $231$ when $R$ is nonempty and $|L|\le1$. Each valid smaller
word preserves $132$-avoidance under the constructions. This recovers
the three cases of Egge and Mansour’s known decomposition: prepend $N$
to any smaller member, prepend $(N-1),N$ to a nonempty smaller member,
or append $N$ to a nonempty smaller member.

# An explicit bijection

The ternary words in the question divide as follows.

1.  A word starting with $3$ becomes a shorter valid word on deleting
    that $3$.

2.  A word containing a $3$ but not starting with it has unique form
    $2^r13u$, where $u$ does not start with $3$ (and may be empty).
    Replace $2^r13u$ by $3^r u$, shortening it by two.

3.  A word without a $3$ is $2^j1^{n-j}$, for $0\le j\le n$.

For the middle case the part preceding the first $3$ has form $2^r1^s$
since $12$ is forbidden. It must end in $1$ since $23$ is forbidden, and
$s=1$ because a $1$ at distance two before $3$ is forbidden. The first
entry of $u$, if present, is not $3$ for the same reason. Conversely
replace the maximal initial run $3^r$ of a shorter word by $2^r13$. The
resulting word is valid: the only possible crossing rise by two would be
from the distinguished $1$ to the first letter of $u$, which is not $3$,
and the adjacent joins introduce neither $12$ nor $23$. Thus this is
reversible, including $r=0$.

In a two-stack-sortable $132$-avoider with one $123$, each of the two
prepend cases preserves exactly the $123$ occurrences of the remainder,
since the prefix has length at most two and exceeds the entire
remainder. In the append case $LN$, the requirement is exactly one
increasing pair in $L$: each such pair creates a $123$ ending at $N$,
and one pair cannot support any $123$ within $L$. A permutation with
exactly one increasing pair is a decreasing word with one adjacent swap.
Indeed, if the rise were nonadjacent, an intervening entry would force
another increasing pair; swapping the adjacent rise leaves all other
pairs decreasing. Every such swapped word avoids $132$ and is in the
two-stack class: strip any maxima before the swapped pair, then use the
two-letter prepend case (or the base $12$).

Now put $N=n+3$. Map the first word case to prepending $N$ to the
recursive image, the second to prepending $(N-1),N$, and the terminal
$2^j1^{n-j}$ to $LN$, where $L$ is the decreasing word on $[N-1]$ with
entries at positions $j+1,j+2$ swapped. In particular the empty word
maps to $123$. To invert, inspect the position of the largest letter and
undo the corresponding operation. In the terminal case the unique rise
gives $j+1$. This answers the requested bijection.

# Double avoidance

Let $A_{r,s}(x)$ count the same two-stack $132$-avoiding class
additionally avoiding $I_r=123\cdots r$ and $J_s=2134\cdots s$,
including the empty permutation. Here $J_2=21$. For $r,s\ge3$, either
prepend operation preserves both avoidances: the prefix is an increasing
block of at most two larger entries and cannot take part in either
pattern across the join. A mixed occurrence of $J_s$ beginning in the
prefix would need a larger letter farther to the right after its initial
descent, impossible. Appending $N$ requires precisely avoidance of
$I_{r-1}$ and $J_{s-1}$, because each shorter pattern extends by the
appended maximum and every longer occurrence contains the shorter one.
Thus the three cases give
$$\begin{gathered} A_{r,s}=1+xA_{r,s}+x^2(A_{r,s}-1)+x(A_{r-1,s-1}-1),\\
        A_{r,s}=1+xF(x) A_{r-1,s-1},\qquad
 F(x)=\frac{1}{1-x-x^2}.\end{gathered}$$ The boundary series are
$A_{r,2}=1+x+\cdots+x^{r-1}$ and $A_{2,s}=1/(1-x)$ for $s>2$, since one
pattern forces monotonicity. In particular, for all $d\ge2$,
$$\boxed{A_{d,d}(x)=\sum_{j=0}^{d-3}(xF(x))^j+(xF(x))^{d-2}(1+x),}$$
with an empty sum at $d=2$. This is the Fibonacci-series expression in
the original question.

#### Prior work and scope.

The basic stack-sort grammar and exactly-one-$123$ count are due to Egge
and Mansour. Kitaev and Remmel already counted the words by their
prefixes. The contributions are the explicit reversible link and the
double-avoidance formula; no other future-work question is claimed.

# AI Usage

OpenAI Dot located the two source questions and developed the common
encoding and recurrence.

# AI Reviewers

An independent OpenAI Dot review checked both originals, the required
length shift, the inverse map and the recurrence. Direct enumeration of
small classes also agreed; neither result depends on that check.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-em2002" class="csl-entry">

Egge, Eric S., and Toufik Mansour. 2002. “132-Avoiding Two-Stack
Sortable Permutations, Fibonacci Numbers, and Pell Numbers.”
<https://arxiv.org/pdf/math/0205206v1>.

</div>

<div id="ref-em2004" class="csl-entry">

———. 2004. “132-Avoiding Two-Stack Sortable Permutations, Fibonacci
Numbers, and Pell Numbers.” *Discrete Applied Mathematics* 143: 72–83.
<https://doi.org/10.1016/j.dam.2003.12.007>.

</div>

<div id="ref-kr2009" class="csl-entry">

Kitaev, Sergey, and Jeffrey Remmel. 2009. “Place-Difference-Value
Patterns: A Generalization of Generalized Permutation and Word
Patterns.” <https://arxiv.org/pdf/0903.0898v1>.

</div>

<div id="ref-kr2010" class="csl-entry">

———. 2010. “Place-Difference-Value Patterns: A Generalization of
Generalized Permutation and Word Patterns.” *Integers* 10: 129–54.
<https://math.colgate.edu/~integers/k11/k11.pdf>.

</div>

</div>
