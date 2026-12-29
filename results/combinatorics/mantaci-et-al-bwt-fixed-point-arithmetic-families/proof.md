# Arithmetic Families of Burrows–Wheeler Fixed Points (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every prescribed nonminimum-letter skeleton, the gap vectors of circular Burrows–Wheeler fixed points form a finite disjoint union of arithmetic progressions, each restricted to an explicitly determined integer interval. The families follow from sorting the relative gap lengths, determining the ranks of the nonminimum letters, and proving that the resulting integer linear system always has full row rank. This gives a uniform characterization of all exponents of binary fixed points, answering the question of Mantaci, Restivo, Rosone, Russo and Sciortino (2017), without restrictions on repeated rotations or zero-length intermediate gaps.

## Original question

Mantaci, Restivo, Rosone, Russo and Sciortino [MRRRS17](https://doi.org/10.3233/FI-2017-1566) study the fixed points of the circular Burrows–Wheeler transform (BWT). For an ordered binary alphabet $a<b$, they write
$$
w=b^{h_1}a^{k_1}\cdots b^{h_l}a^{k_l},
\qquad h_1,k_l>0,\quad h_i,k_i\ge0,
$$
and ask on [p. 7, Section 4](https://arpi.unipi.it/retrieve/e0d6c92c-75cb-fcf8-e053-d805fe0aa794/FI_2017_postprint.pdf#page=7):

> What are the possible exponents $h_1,k_1,h_2,k_2,\ldots,h_l,k_l$ such that $w$ is a fixed point?

In [Section 5, p. 13](https://arpi.unipi.it/retrieve/e0d6c92c-75cb-fcf8-e053-d805fe0aa794/FI_2017_postprint.pdf#page=13), they again ask for “an explicit characterization for fixed points in the general case.” Their Theorem 3.4 gives a recognition criterion in terms of a permutation; Propositions 4.1–4.5 give explicit families when one letter occurs at most four times. We give a uniform description of all gap lengths, with no bound on either letter count. The decisive step is to show that, once the relative order of the gaps is specified, the fixed-point conditions are independent linear equations with one free parameter.

## Transform and statement

A word of length $n\ge1$ has $n$ cyclic rotations, counted by starting position, including repeated copies if the word is periodic. Sort these rotations lexicographically in nondecreasing order. The BWT is the word formed by reading their final letters in this order. A fixed point is a word equal to its BWT. This is the circular transform, without an end marker. The empty word is fixed by convention, and all constant words $a^n$ (for any alphabet letter $a$ and integer $n\ge1$) are fixed.

Let $a$ be the least letter occurring in a nonconstant word. In a BWT fixed point the first letter is strictly greater than $a$. Indeed a least cyclic rotation begins with a longest circular run of $a$'s, whose preceding letter is not $a$. Dually the greatest rotation begins with a longest run of the greatest occurring letter, and is preceded by a strictly smaller letter. In particular every nonconstant binary fixed point starts with $b$ and ends with $a$.

Fix a nonempty sequence $C=(c_1,\ldots,c_m)$ of letters strictly greater than $a$; call it the skeleton. Each word beginning at a non-$a$ letter with this skeleton has the unique form
$$
w=c_1a^{g_1}c_2a^{g_2}\cdots c_ma^{g_m},
\quad g_i\in\mathbb Z_{\ge0},\quad\sum_{i=1}^m g_i>0. \tag{1}
$$
In the binary case $c_i=b$ for every $i$. Replacing each $b$-run of the original notation by individual letters gives its vector $g=(g_1,\ldots,g_m)$, with zeros between consecutive $b$'s. Conversely, collecting the consecutive runs recovers the word in the original notation. Any permissible exponents in that notation can therefore be tested through this expansion, even when some exponents are zero.

A weak order type of the gaps specifies every comparison $g_i<g_j$, $g_i=g_j$, or $g_i>g_j$, consistently with a total ordering of the blocks of indices with equal gap lengths. There are finitely many such types for a fixed $m$.

### Theorem 1

Fix a skeleton $C$. For each weak order type, the gap vectors in (1) giving BWT fixed points form either the empty set or a single arithmetic progression of integer vectors, restricted to an integer interval. The progression, its residue class, and the interval are given explicitly below by determinants, congruences, and linear inequalities. Thus the fixed points with prescribed skeleton are a finite disjoint union of such families. In particular this solves the binary exponent question for every number $m$ of occurrences of $b$. There is no restriction to primitive words or positive intermediate gaps.

## 1. Ranks of the nonminimum letters

All subscripts on $c_i$ and $g_i$ in cyclic expressions are taken modulo $m$. Define the cyclic sequence of pairs
$$
T_i=((c_{i+1},-g_{i+1}),\ldots,(c_{i+m},-g_{i+m})).
$$
Pairs are ordered lexicographically, first by the alphabet order on the letters and then by the numerical order on the negative gaps. Sequences of pairs are likewise ordered lexicographically.

For each $j=1,\ldots,m$ and each $h=0,\ldots,g_j$, let $R_{j,h}$ be the rotation starting with the last $h$ copies of $a$ in the gap after $c_j$, followed by $c_{j+1}$. For $h=0$, it begins at $c_{j+1}$. These index all $n=m+\sum_j g_j$ rotations by starting position. The final letter of $R_{j,h}$ is $c_j$ when $h=g_j$, and is $a$ otherwise. This includes $g_j=0$: then the rotation beginning at $c_{j+1}$ is preceded by $c_j$.

The rotations sort first by decreasing $h$, because $a$ is smaller than every other letter. Among rotations with equal $h$, their order is the increasing order of $T_j$: after the initial $a$'s, compare the nonminimum letters and then the $a$-gaps following them, a longer gap preceding a shorter one. If the first $m-1$ pairs agree, compare the final nonminimum letters; if these also agree, the final truncated gaps have the same length because all rotations have length $n$. Thus the pair sequence yields the exact comparison. If two pair sequences coincide, their rotations for the same $h$ coincide, with identical last letters. We may break such ties by increasing $j$ without changing the BWT. This accounts for periodic rotations with multiplicity.

Let $r_i$ be the one-based rank of the rotation $R_{i,g_i}$, whose last letter is $c_i$. The rotations with more than $g_i$ leading copies of $a$ contribute $\sum_j\max(g_j-g_i,0)$ earlier rows. Among those with exactly $g_i$ leading copies, precisely the rotations with smaller tuple and index precede it. Therefore
$$
r_i=1+\sum_{j=1}^m\max(g_j-g_i,0)
+\#\{j:g_j\ge g_i,\ (T_j,j)<(T_i,i)\}. \tag{2}
$$
All other output letters are $a$. Formula (2) also shows that the increasing order of the ranks $r_i$ is the decreasing order of $g_i$, with ties broken by increasing $(T_i,i)$.

Let $p=(p_1,\ldots,p_m)$ denote that permutation, and let $\pi=p^{-1}$, so $\pi(i)$ is the position of $i$ in $p$. Set $q_k=g_{p_k}$ and
$$
\eta_k=\#\{j:g_j\ge g_{p_k},\ (T_j,j)<(T_{p_k},p_k)\}.
$$
For a prescribed skeleton and weak order type, all comparisons entering $p$ and $\eta_k$ are determined. No actual numerical gap lengths are needed. Formula (2) reads
$$
r_{p_k}=1+\sum_{j<k}(q_j-q_k)+\eta_k. \tag{3}
$$
Here $q_1\ge\cdots\ge q_m$, $\eta_1=0$, and $r_{p_1}=1$.

The nonminimum letters of the input have positions
$$
s_k=1+\sum_{j<k}(1+g_j),\qquad k=1,\ldots,m.
$$
The input and output words agree exactly when their ordered nonminimum letters and their positions agree. The first requirement is the finite test $c_{p_k}=c_k$ for all $k$, automatic in the binary case. Since $s_1=r_{p_1}=1$, the position requirement is equivalent to agreement of all successive differences. From (3),
$$
r_{p_{k+1}}-r_{p_k}=k(q_k-q_{k+1})+\eta_{k+1}-\eta_k,
$$
whereas $s_{k+1}-s_k=1+g_k=1+q_{\pi(k)}$. Hence the complete linear system for the positions is
$$
kq_k-kq_{k+1}-q_{\pi(k)}
=1+\eta_k-\eta_{k+1},
\qquad k=1,\ldots,m-1. \tag{4}
$$
The order type is enforced by $q_k=q_{k+1}$ for its ties and $q_k>q_{k+1}$ otherwise, together with $q_m\ge0$ and $\sum_k q_k>0$. These conditions, the finite letter test, and (4) are necessary and sufficient for (1) to be fixed. In the binary case one may also impose $g_m=q_{\pi(m)}>0$, which already follows from the fixed-point property.

## 2. Independence of the linear conditions

Write (4) as $Aq=d$ with integer matrix $A$ of size $(m-1)\times m$ and integer right-hand side $d$. For every permutation $\pi$, the matrix $A$ has rank $m-1$. There are no rows if $m=1$. Suppose $m\ge2$ and let $\lambda_1,\ldots,\lambda_{m-1}$ be coefficients of a linear dependence among its rows. Set $\lambda_0=\lambda_m=0$. Comparing coefficients of $q_j$ in this dependence gives
$$
j\lambda_j-(j-1)\lambda_{j-1}=\lambda_{p_j},
\qquad j=1,\ldots,m. \tag{5}
$$
The conventions account for the missing boundary rows. Summing all equations gives $\sum_{j=1}^m\lambda_j=0$. Summing just the first $j$ gives
$$
\lambda_j=\frac1j\sum_{i=1}^{j}\lambda_{p_i}. \tag{6}
$$
If the dependence is nonzero, its entries include a positive maximum $M$ and a negative minimum $N$. Let $j_M$ be the largest index attaining $M$. By (6), the first $j_M$ entries of the permuted list all equal $M$, since their average equals the maximum. At least $j_M$ distinct indices therefore attain $M$, and none exceed $j_M$. Consequently the set of indices attaining $M$ is exactly $\{1,\ldots,j_M\}$. The same argument for the minimum gives another nonempty initial interval, consisting entirely of indices attaining $N$. These intervals cannot be disjoint, contradicting $M>N$. Thus the row dependence is zero.

This proves the full row rank, uniformly for all permutations. The rational solutions of (4) lie on a single affine line. We now make the integer points on that line explicit.

## 3. Arithmetic parametrization

Choose a column $j_*$ whose deletion leaves a nonsingular square matrix $B$. Write $D=\det B\ne0$, and let $a_*$ be the deleted column. Put $q_{j_*}=t$. For each $i\ne j_*$ let $U_i$ be the determinant obtained by replacing column $i$ of the remaining ordered columns of $B$ by $d$, and $V_i$ the determinant obtained by replacing that same column by $-a_*$. Cramer's rule gives
$$
q_i=\frac{U_i+V_it}{D}\quad(i\ne j_*),\qquad q_{j_*}=t. \tag{7}
$$
Here column indices refer to their original indices in $A$. For integer solutions, $t$ must be an integer and $D$ must divide each $U_i+V_it$. Each latter requirement is a linear congruence, either inconsistent or one residue class modulo $|D|/\gcd(|D|,V_i)$. A modulus of one imposes no restriction. Their intersection is either empty or a single residue class by the generalized Chinese remainder theorem. Thus, in the nonempty case, write
$$
t=t_0+Lz,\qquad z\in\mathbb Z,\quad L\ge1. \tag{8}
$$
For $m=1$ take $t=q_1$, $D=1$, and no congruences.

Substitute (8) into (7) and then into the order-type conditions, nonnegativity and positive total gap length. All the remaining conditions are linear equalities or inequalities in the single integer $z$. Their intersection is an explicitly determined integer interval, possibly empty, a singleton, or unbounded in one direction. For every integer in this interval, return the gap vector $g_i=q_{\pi(i)}$. It is an affine function of $z$ with integral step. Its step is not zero, since the free coordinate has step $L$. Nonnegativity excludes an interval unbounded in both directions. Conversely, every admissible fixed word lies in this arithmetic progression of its own weak order type by the equivalence in Section 1. Distinct types are disjoint. This proves Theorem 1.

In particular, for a fixed skeleton the generating series counted by word length is rational: each finite parameter interval contributes a polynomial, and each unbounded permissible ray has strictly positive growth in the total length in its outward direction, because its coordinates are all nonnegative and its step is nonzero. Its contribution is a monomial divided by $1-x^d$ for some positive integer $d$.

## 4. Examples

For $m=1$ all words $ba^g$ with $g>0$ are fixed. For $m=2$, if $g_1<g_2$, then $p=(2,1)$ and $\eta_1=\eta_2=0$; (4) gives $g_2=2g_1+1$. The other two weak orders have no mixed fixed point: if $g_1>g_2$, (4) forces $g_2=-1$; if $g_1=g_2$, both gaps vanish. This recovers the original Proposition 4.1, including $g_1=0$.

The vector $(0,2,0,2)$ for $m=4$ gives $w=b^2a^2b^2a^2$, which is periodic. In increasing order its distinct rotations are $aabbaabb$, $abbaabba$, $baabbaab$, and $bbaabbaa$, each occurring twice. Reading their last letters with multiplicity returns $bbaabbaa$. Dolce and Hughes [DH26](https://dolcefra.pages.fit/papers/jm26.pdf) already identified this nonprimitive fixed point and the omission of this word from the original four-letter lists.

## Related work

The original recognition criterion [MRRRS17, Theorem 3.4, pp. 6–7](https://doi.org/10.3233/FI-2017-1566) uses the stable standard permutation and the FL mapping. Their explicit families in Propositions 4.1–4.5 came from relative-gap comparisons and case-by-case linear conditions for small counts. The new ingredient is the uniform rank formula (2), its reduction to the system (4), and the all-permutation independence proof (5)–(6). These establish arithmetic families for arbitrary counts; the number of weak order types need not be small. No new recognition theory or optimal listing complexity is claimed.

Dolce and Hughes [DH26, p. 3, Proposition 1 and footnote 1](https://dolcefra.pages.fit/papers/jm26.pdf) give the nonprimitive classification: constant words and $(b^2a^2)^2$ for $a<b$. Their Theorems 3–5 treat minimum and one-extra-run cases, including larger alphabets; Theorem 6 concerns return words of interval exchanges. We credit these classifications and do not claim their subclasses or the periodic example as new. Likhomanov and Shur [LS11](https://logic.pdmi.ras.ru/csr2011/sites/default/files/talks/CSR2011_June17_17_00_Likhomanov/index.pdf#page=14) characterize BWT images, a distinct condition from the word being its own transform. The same-author work [MRRS17](https://doi.org/10.1007/978-3-319-66396-8_21) studies words with an unchanged run count under the BWT; equal run counts do not imply equal words.

The present result answers the original binary exponent question and its general characterization request by describing the fixed points on each specified nonminimum-letter skeleton. It also covers larger alphabets by the same rank argument. It makes no claim about bijective, alternating, or end-marked transforms.

## References

- [MRRRS17] S. Mantaci, A. Restivo, G. Rosone, F. Russo and M. Sciortino. *On Fixed Points of the Burrows-Wheeler Transform*. Fundamenta Informaticae 154(1–4), 277–288 (2017). [doi:10.3233/FI-2017-1566](https://doi.org/10.3233/FI-2017-1566).
- [DH26] F. Dolce and C. B. Hughes. *Some Results on Fixed Points of the Burrows-Wheeler Transform*. 20th Mons Days of Theoretical Computer Science, Naples, 7–10 September 2026. [Some Results on Fixed Points of the Burrows-Wheeler Transform](https://dolcefra.pages.fit/papers/jm26.pdf).
- [LS11] K. M. Likhomanov and A. M. Shur. *Two Combinatorial Criteria for BWT Images*. Computer Science – Theory and Applications, LNCS 6651, 385–396 (2011). [doi:10.1007/978-3-642-20712-9_30](https://doi.org/10.1007/978-3-642-20712-9_30); [Two Combinatorial Criteria for BWT Images](https://logic.pdmi.ras.ru/csr2011/sites/default/files/talks/CSR2011_June17_17_00_Likhomanov/index.pdf#page=14).
- [MRRS17] S. Mantaci, A. Restivo, G. Rosone and M. Sciortino. *Burrows-Wheeler Transform and Run-Length Enconding*. WORDS 2017, LNCS 10432, 228–239 (2017). [doi:10.1007/978-3-319-66396-8_21](https://doi.org/10.1007/978-3-319-66396-8_21).

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
