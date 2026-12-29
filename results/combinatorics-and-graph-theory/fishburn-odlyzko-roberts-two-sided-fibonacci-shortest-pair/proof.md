# The shortest-pair conjecture for two-sided generalized Fibonacci sequences is false (1989)

**Abstract.** Fishburn, Odlyzko and Roberts conjectured that the shortest two-sided generalized Fibonacci sequence containing two prescribed positive integers $a\le b$ has length at most one more than the shortest sequence containing $b$. We disprove the conjecture by showing $f(51,60)=10$, whereas $f(60)=8$. The lower bound reduces to a small exhaustive table of possible early construction states, obtained by hand from the extension rule.

## The conjecture

A two-sided generalized Fibonacci sequence, or TGF, is a finite list of positive integers constructed from the one-term list $(1)$. At each step a new term is placed at either end of the current list and must be the sum of a nonempty contiguous block of old terms adjacent to that end. In particular $(1,1)$ is the unique two-term TGF.

For positive integers $k_1,\ldots,k_m$, let $f(k_1,\ldots,k_m)$ denote the minimum length of a TGF containing the specified terms as a subsequence in some order, not necessarily contiguously, with repetitions counted according to multiplicity. These are the definitions in ([Fishburn–Odlyzko–Roberts (1989)](https://doi.org/10.1080/00150517.1989.12429550), pp. 352, 354, 358). Fishburn, Odlyzko and Roberts conjectured
$$
 f(k_1,k_2)\le f(k_2)+1\qquad (k_1\le k_2)
$$
on [p. 354](https://www.fq.math.ca/Scanned/27-4/fishburn.pdf#page=3), having verified it for $k_2\le16$ in [Section 3, p. 358](https://www.fq.math.ca/Scanned/27-4/fishburn.pdf#page=7). We refute it.

**Theorem.**
The shortest lengths satisfy
$$
 f(51,60)=10,\qquad f(60)=8.
$$


## Stage totals and a finite exclusion

For a list $S$ let $T(S)$ be its total. A prefix sum is the sum of a nonempty block of terms starting at the left end, and a suffix sum is defined analogously at the right end. Both include the total; when discussing omitted terms, we also allow the empty sum $0$.

Each extension at most doubles the total. Hence a length-$j$ list has total at most $2^{j-1}$, and a term first added at stage $j\ge2$ is at most $2^{j-2}$. Reversing any TGF gives another TGF.

**Lemma.**
No length-seven TGF of total $51$ or $60$ has a prefix or suffix sum equal to $9$.


**Proof.**
By reversal, suppose that $9$ is a prefix sum. The previous length-six list has total at most $32$, so the seventh term was at least $51-32=19$. It must have been added at the right: a left addition greater than $9$ would prevent any prefix sum of $9$. The length-six predecessor therefore already had prefix sum $9$. Its total is at least $\lceil51/2\rceil=26$.

The length-five predecessor has total at most $16$. The sixth term was consequently at least $26-16=10$ and must likewise have been added at the right. Thus the length-five list has prefix sum $9$ and total at least $13$. Its length-four predecessor has total $7$ or $8$, and its length-three predecessor must have total $4$, so is either $(1,1,2)$ or $(2,1,1)$.

The permitted extensions of these two length-three lists give the following complete table of length-four lists having total at least $7$.


| $S_4$ | $T(S_4)$ | Prefix sums | Admissible fifth term $a$ |
| :--- | :--- | :--- | :--- |
| $(1,1,2,3)$ | 7 | $1,2,4,7$ | 7 |
| $(3,2,1,1)$ | 7 | $3,5,6,7$ | 6 |
| $(4,1,1,2)$ | 8 | $4,5,6,8$ | 5 |
| $(1,1,2,4)$ | 8 | $1,2,4,8$ | 8 |
| $(4,2,1,1)$ | 8 | $4,6,7,8$ | none |
| $(2,1,1,4)$ | 8 | $2,3,4,8$ | none |


The last column is obtained as follows. The fifth term cannot be added at the right, since then the old prefix sums are at most $8$, and the only new prefix sum is the new total, at least $13$. The fifth term must therefore be an old prefix sum $a$; it must satisfy $T(S_4)+a\ge13$ and $9-a$ must be an old prefix sum or zero. Testing these two conditions in the preceding table gives the four possible length-five lists
$$
 (5,4,1,1,2),\quad (6,3,2,1,1),\quad
 (7,1,1,2,3),\quad (8,1,1,2,4).
$$
The sixth term must be added at the right and give total at least $26$. The largest proper suffix sums of these four lists are $8,7,7,8$, respectively. A proper suffix extension would give total at most $24$. Hence the sixth addition must equal the entire length-five total, giving exactly the following possibilities.


| $t=T(S_6)$ | $S_6$ | Prefix sums including $0$ |
| :--- | :--- | :--- |
| 26 | $(5,4,1,1,2,13)$ | $0,5,9,10,11,13,26$ |
| 26 | $(6,3,2,1,1,13)$ | $0,6,9,11,12,13,26$ |
| 28 | $(7,1,1,2,3,14)$ | $0,7,8,9,11,14,28$ |
| 32 | $(8,1,1,2,4,16)$ | $0,8,9,10,12,16,32$ |


For the seventh extension at the right to produce total $u$, its added suffix sum must equal $u-t$. Equivalently, it must omit a prefix sum of $2t-u$ from the length-six list. For $u=51$ these omitted sums are $1,1,5,13$, respectively, none of which appears in the corresponding row. For $u=60$ the first three rows have $2t<60$; the last row would omit $4$, also absent. This proves the lemma.


## Excluding both target terms in nine stages

All terms present by the time the construction reaches length seven are at most $2^5=32$. Thus a TGF of length at most nine containing the two distinct terms $51$ and $60$ would have length exactly nine, and the targets would be the eighth and ninth additions. Denote the length-seven predecessor by $S$ and its total by $T$. The first target addition is at least $51$, so
$$
 51\le T\le64.
$$
There are two cases.

**The same end.**
If the targets are added at the same end, $51$ must be added first: a new term is at least as large as the old term at that end. By reversal both additions may be placed at the left. The seed $S$ must have a prefix sum $51$. To add $60$ immediately afterward, the new left prefix must consist of the term $51$ and old terms summing to $9$. Thus $S$ has both prefix sums $9$ and $51$.

The seventh term in $S$'s construction has size at least $T-32\ge19$. It could not have been added at the left and so was added at the right. Every old prefix sum is at most $32$, and the only new prefix sum is the total $T$. The prefix sum $51$ must therefore equal $T$, contrary to the lemma.

**Opposite ends.**
By reversal we may suppose that $51$ is placed at the left and $60$ at the right, in either chronological order. The second addition cannot include the first target in its sum: doing so from the opposite end would require all of $S$ and the first target, with sum at least $102>60$. Thus $S$ itself has a prefix sum $51$ and a suffix sum $60$. It also has the complementary (possibly empty) suffix sum $T-51$ and prefix sum $T-60$, so $T\ge60$.

If $T>60$, both complementary sums are positive and at most $13$. But the seventh term was at least $T-32\ge29$ and sits at one end of $S$. It prevents every positive end sum at that end of size at most $13$, a contradiction. If $T=60$, there is a suffix sum $T-51=9$, contrary to the lemma.

Both cases have been excluded, proving $f(51,60)\ge10$.

## Attainment

The following ten-term list is a TGF:
$$
 (51,29,14,8,4,2,1,1,59,60).
$$
Starting from $(1,1)$, add $2,4,8,14,29,51$ successively at the left, using the adjacent prefix sums
$$
\begin{aligned}
 2&=1+1,&4&=2+1+1,\\
 8&=4+2+1+1,&14&=8+4+2,\\
 29&=14+8+4+2+1,&51&=29+14+8.
\end{aligned}
$$
Then add $59=1+1+2+4+8+14+29$ at the right, followed by $60=59+1$ at the right. These sums use contiguous terms at the respective ends. Hence $f(51,60)=10$.

The single-target formula in ([Fishburn–Odlyzko–Roberts (1989)](https://doi.org/10.1080/00150517.1989.12429550), Theorem 4, p. 358) is
$f(k)=\lceil\log_2 k\rceil+2$ for $k\ge2$, so $f(60)=8$. Explicitly, $60$ cannot occur by stage seven and occurs in the eight-term TGF
$$
 (60,32,16,8,4,1,1,2).
$$
Construct it from $(1,1)$ by adding $2$ at the right, then $4,8,16,32$ at the left using the full previous total, then $60=32+16+8+4$ at the left. Thus
$$
 f(51,60)=10>9=f(60)+1,
$$
as asserted.

## Scope

This refutes the explicitly conjectured sharp increment of one. It does not settle the broader question whether $f(k_1,k_2)-f(k_2)$ is bounded by some constant, nor the analogous three-target question (see ([Fishburn–Odlyzko–Roberts (1989)](https://doi.org/10.1080/00150517.1989.12429550), Section 4, p. 360)). The later study of elementary and sub-Fibonacci sequences by Fishburn and Roberts ([Fishburn–Roberts (1993)](https://doi.org/10.1016/0166-218X(93)90236-H)) concerns related but differently defined nondecreasing sequences; its full text was not accessible for comparison. No absolute priority claim is made.

## AI Usage
OpenAI Dot developed the counterexample and the finite exclusion argument.

## AI Reviewers
A separate OpenAI Dot researcher independently verified the mathematical proof, all finite cases, original question, and scoped prior work. No human peer review or proof-assistant verification is claimed.
