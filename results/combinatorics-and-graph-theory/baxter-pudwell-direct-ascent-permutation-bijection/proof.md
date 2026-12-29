# A Direct Bijection for the Baxter–Pudwell Pattern Classes (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The question

An ascent sequence $x=x_1\cdots x_n$ consists of nonnegative integers with $x_1=0$ and



$$
x_i\le1+\#\{j:1\le j<i-1,\ x_j<x_{j+1}\},\qquad i\ge2.
$$



A classical pattern is an order-isomorphic subsequence, with equalities preserved. Let $\mathcal A_n$ be the ascent sequences avoiding $021,102$ and $\mathcal P_n$ the permutations of $[n]$ avoiding $123,3241$. By [Baxter–Pudwell (2014), arXiv:1406.4100v1, p. 21](https://arxiv.org/pdf/1406.4100v1#page=21), and the [journal version (2015), Proposition 12, p. 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p58/pdf#page=16), the classes have the common count $3\cdot2^{n-1}-\binom{n+1}{2}-1$ for $n\ge1$. The authors asked for a direct combinatorial bijection, not another enumeration. [Egge (2022), arXiv:2208.01484v1, p. 37](https://arxiv.org/pdf/2208.01484v1#page=37) reiterated this distinction.

**Theorem.** For every $n\ge0$, there is an explicit length-preserving bijection $\mathcal P_n\longleftrightarrow\mathcal A_n$.

## 1. The ascent-sequence normal form

The following description also follows from [Baril–Khalil–Vajnovszki (2021), Corollary 1 and Proposition 11, pp. 3, 7](https://arxiv.org/pdf/1912.10447v3#page=7). Avoiding 021 is equivalent to the positive letters being weakly increasing, since the initial 0 precedes every pair of positive letters. Every binary sequence starting with 0 is an ascent sequence avoiding both patterns.

Suppose now that the maximum is at least 2. The first positive is 1 by the ascent-sequence bound. A zero between this first positive and the first value at least 2 would give 102. After seeing a value at least 2, once a zero occurs, any later positive is at least 2 by 021 avoidance, so the earlier 1 and this zero followed by that positive form 102. Thus all entries before the terminal zeros are weakly increasing. Their successive increases must be at most 1: inductively, if every earlier strict increase is exactly 1, the current maximum is the number of earlier ascents, and the ascent bound allows at most one more.

Consequently every nonbinary sequence has the unique form



$$
x=(0,b_1,b_1+b_2,\ldots,b_1+\cdots+b_k,\underbrace{0,\ldots,0}_{t}),
$$



where $b=b_1\cdots b_k$ is a binary word with at least two 1s, and $t\ge0$. Conversely, these sequences satisfy the ascent bound and avoid both patterns. The positive endpoint before the terminal zeros makes $t$ unique. Write



$$
b=0^{a-1}1\,0^{d-1}1w,\qquad
 a,d\ge1,\quad w\in\{0,1\}^*.
$$



The two distinguished 1s are the first two of $b$. Thus the nonbinary avoiders correspond exactly to $(a,d,t,w)$ with $n-1=a+d+t+|w|$.

## 2. Permutation insertion histories

The empty objects pair with each other. For $n\ge1$ a member of $\mathcal P_n$ is built uniquely by inserting the successive new maxima $2,\ldots,n$ into allowed slots, starting from $(1)$. Every intermediate restriction to the smallest entries is an avoider.

For an avoider $\pi$ of size $m$, let $j$ count the entries preceding the new maximum. A new 123 would require an increasing pair before it. Hence the prefix of length $j$ must be decreasing. A new 3241 must use the new maximum as its third entry. For $j\ge2$ and decreasing prefix, this occurs precisely when some suffix entry is smaller than $\pi_2$: the largest possible second entry of a descending prefix pair is $\pi_2$, and $(\pi_1,\pi_2)$ witnesses existence.

Slots 0 and 1 are therefore always allowed, and a slot $j\ge2$ is allowed iff its prefix is decreasing and every suffix entry exceeds $\pi_2$. This exact condition also appears in [The Omega Institute's treatment of Egge's different Fishburn counting conjecture](https://the-omega-institute.github.io/trureturing-mdbook/Problems/egge-fishburn-conjecture-10-11.html), [classical active-slot lemma at an archived revision](https://github.com/the-omega-institute/trureturing/blob/9450ba74f4e40aaf5505fa6ac25628eeface1ac9/D5/S3/Combinatorics/Fishburn/FishburnTenElevenClassicalSites.lean#L19). At most one extra site is allowed: if $j<j'$ were both allowed extra sites, the longer decreasing prefix would force $\pi_{j+1}<\pi_2$, contradicting the suffix condition at $j$. Denote the two ordinary slots by 0,1 and the unique extra slot, when it exists, by 2. The history $H$ is a word of length $n-1$ over these symbols. The inverse is direct: successively insert each new maximum into the specified slot, with 2 denoting this extra slot rather than the slot of index 2.

Introduce the predicates:

- $F$: the first $\pi_1$ entries are $\pi_1,\pi_1-1,\ldots,1$.
- $S$: the extra slot exists.

For size at least 2, the five states are:
- D: all decreasing;
- A: first entry 1, not D;
- B: F true, first entry at least 2, not D;
- C: S true, F false;
- E: neither F nor S.

They partition the avoiders: F with first entry at least 2 implies that the slot after that initial descending segment is extra; D also has an extra slot at the end. A has decreasing run length 1 and no extra slot. The transition table is:

| State | 0 | 1 | 2 |
|---|---|---|---|
| D | D | E | B |
| A | C | A | — |
| B | C | E | B |
| C | E | E | C |
| E | E | E | — |

The singleton root has transitions 0→D and 1→A.

To prove this, inserting a new maximum at 0 gives F iff the old permutation was decreasing. It gives S iff the old F holds: the new second entry is the old first entry, so the extra slot must follow a decreasing prefix containing all old entries smaller than that entry. This is precisely old F. Inserting at 1 gives initial decreasing run of length one, so S fails and F holds iff the first entry is 1. Inserting at the extra slot preserves S, since the old decreasing prefix and the suffix condition remain valid, with the new maximum at the beginning of the suffix. It preserves F: the old first entry and all smaller entries stay in the same relative order; when F held, the extra slot was after their entire initial segment. Insertion of a larger entry cannot create a missing initial segment. The new permutation is not decreasing, because it contains the new maximum after at least two old entries. This proves all rows.

All binary histories are legal. Every history containing a 2 has exactly one of the following forms, where $a,d\ge1$, $c\ge0$, and $v$ is an arbitrary binary word, possibly empty:



$$
\begin{array}{ll}
\mathrm{I}&0^a2^d,\\
\mathrm{II}&0^a2^d1v,\\
\mathrm{III}&1^a0\,2^dv,\\
\mathrm{IV}&0^a2^d0\,2^cv.
\end{array}
$$



Starting with 0 leaves the root in D; a first 2 can occur only after a nonempty all-zero run (using 1 before that would enter E). That 2 takes D to B. Thereafter one stays in B through a run of 2s and may stop (I), leave by 1 to E (II), or leave by 0 to C and stay there through any number $c$ of 2s before stopping or entering E by a binary letter (IV). Starting with 1 leaves the root in A; a nonempty all-one run followed by 0 enters C. To reach a 2 this must be immediately followed by a nonempty 2-run; any binary letter thereafter enters E (III). E is absorbing for binary letters and has no 2. The first symbol and maximal runs determine the decomposition uniquely.

## 3. The bijection and inverse

From a permutation, take its insertion history $H$. If it is binary, associate the ascent sequence starting with 0 followed literally by $H$. Every binary ascent avoider is obtained uniquely this way.

For a history containing 2, use the unique form above and carry $a,d$ unchanged in the nonbinary ascent normal form. Determine the remaining parameters as follows:

| $H$ | $t$ | $w$ |
|---|---:|---|
| $0^a2^d$ | 0 | empty |
| $0^a2^d1v$ | 0 | $1v$ |
| $1^a0\,2^dv$ | 0 | $0v$ |
| $0^a2^d0\,2^cv$ | $c+1$ | $v$ |

Take cumulative increments of $b=0^{a-1}1\,0^{d-1}1w$, beginning at 0, and append $t$ zeros. The lengths agree because $|H|=a+d+|w|+t$ in each row.

The inverse is explicit. From a nonbinary ascent sequence recover $a,d,t,w$. If $t\ge1$, take form IV with $c=t-1$ and $v=w$. If $t=0$, an empty $w$ gives I, $w$ beginning with 1 gives II, and $w$ beginning with 0 gives III, removing that first symbol to obtain $v$ in II and III. This reconstructed history is legal by the state transitions, so its unique permutation can be recovered by successive insertions. For a binary ascent sequence, simply remove its first zero. Therefore the map and inverse are direct, and do not compare ranks or enumerate either class. The singleton and empty cases are included.

For example, history 002201 has form IV, $a=d=2,c=0,v=1$, giving increment word 01011 and one terminal zero; the ascent sequence is $(0,0,1,1,2,3,0)$.

## Earlier work

The equality of cardinalities and the explicit direct-bijection question are from the 2014/2015 Baxter–Pudwell paper. The first normal form is earlier, in [Baril–Khalil–Vajnovszki, DOI 10.46298/dmtcs.6002](https://doi.org/10.46298/dmtcs.6002), Corollary 1 and Proposition 11. The active-slot condition is also earlier in [The Omega Institute (2026)](https://the-omega-institute.github.io/trureturing-mdbook/Problems/egge-fishburn-conjecture-10-11.html), whose result concerns Egge's distinct Fishburn enumeration rather than a cross-family bijection from classical avoiders to ascent sequences. [Liu–Kitaev–Zhang (2026), DOI 10.46298/dmtcs.17977](https://doi.org/10.46298/dmtcs.17977), Theorem 3.4, identifies the ascent sequence class of this note with the class avoiding 0102 and 0121 and uses the prior enumeration. The contribution here is the explicit four-case reversible map between the classical permutation insertion histories and ascent sequences. No absolute firstness or novelty of the old structural descriptions or count is claimed.

## AI Usage

OpenAI Dot developed the bijection, checked its inverse, located the original source and related work, and prepared the manuscript.

## AI Reviewers

A separate OpenAI Dot researcher independently audited both avoidance conditions, the five-state insertion rules, all four cases, the inverse, and the source and literature. That review identified the earlier credited normal form and active-slot criterion. No formal proof-assistant verification of this bijection is claimed.
