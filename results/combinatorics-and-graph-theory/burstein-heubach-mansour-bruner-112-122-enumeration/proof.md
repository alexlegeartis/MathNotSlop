# Words, multiset permutations and compositions avoiding 112 and 122 (2001)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The number of permutations of an arbitrary multiset avoiding both patterns 112 and 122 is an explicit product of three simple transfer matrices, depending on each multiplicity only through whether it is one, two or at least three. Summing this product gives a fully multivariate rational generating function and the weighted composition enumeration. Its leading asymptotic for unrestricted compositions is $\log c(n)=2^{-1/2}\sqrt n\log n+O(\sqrt n)$. The formulas extend the known regular-multiset generating tree to arbitrary multiplicities.

## Original question and previous results

Burstein and Mansour [1, §4, p. 11 of the 2001 preprint] leave simultaneous avoidance of $112$ and $122$ unresolved for words on a fixed alphabet. Heubach and Mansour [2, author manuscript p. 14] pose the corresponding enumeration problem for arbitrary multiset permutations and compositions, using subsequence patterns and weighted parts. They write: “Unfortunately, the case of the pair (112,122) remains unsolved.”

Lackner [3, Remark 4.4.6] and Bruner [4, Remark 2.4] solve the regular-multiset cases and explicitly leave unequal multiplicities open. Their largest-letter insertion argument and first-repetition labels are the starting point of our proof; in particular, they already obtain the Catalan numbers when every multiplicity is two, and $2^{d-1}$ when all $d$ multiplicities are at least three, including unequal multiplicities [4, Remark 2.5]. The issue is the dependence of the generating tree on the next multiplicity. We resolve that dependence by three transfer matrices and obtain a weighted generating function, explicit block kernels and asymptotic consequences. We do not claim these earlier insertion ideas or uniform cases as new.

## Enumeration theorem

Let $A=\{a_1<\cdots<a_d\}$ be an ordered alphabet. For a nonnegative vector $m=(m_1,\ldots,m_d)$ let $N(m)$ count distinct words containing exactly $m_i$ copies of $a_i$, with no indices $i<j<k$ satisfying either $w_i=w_j<w_k$ or $w_i<w_j=w_k$. The empty word is counted once.

Define matrices indexed by $1\le r,s\le d+1$:
$$
\begin{aligned}
T_0(r,s)&=\mathbf1_{s=r},\\
T_1(r,s)&=r\mathbf1_{s=r+1},\\
T_2(r,s)&=\mathbf1_{2\le s\le r+1},\\
T_3(r,s)&=r\mathbf1_{s=2}.
\end{aligned}
$$
Write $e_1^T$ for the unit row at state $1$, $\mathbf1$ for the all-ones column, and $\tau(m)=\min(m,3)$. Then
$$
N(m)=e_1^T\prod_{i=1}^{d}T_{\tau(m_i)}\mathbf1.
$$
Products throughout are in increasing order of $i$. In particular, the number depends on the ordered multiplicities only through their truncation at three, and can be evaluated in $O(d^2)$ elementary integer arithmetic operations with $O(d)$ integer state slots.

## Proof by insertion

For an avoiding word $w$ of length $L$, let $r(w)$ be the position of its earliest repeated letter (the second appearance of any letter), or $L+1$ if all letters are distinct. In particular $r(\varnothing)=1$. Its first $r(w)-1$ letters are distinct.

Insert $m\ge1$ copies of a new largest letter $M$. The earlier insertion argument of Bruner [4, Theorems 2.1–2.2] gives the two constraints: to avoid $122$ at least $m-1$ copies of $M$ precede every old letter; to avoid $112$ the last $M$ precedes the first repeat in the old word. Together these give exactly the words
$$
M^{m-1}w_1\cdots w_jM w_{j+1}\cdots w_L,
\qquad 0\le j<r(w).
$$
Indeed any forbidden pattern newly created must involve $M$, which can only be its largest letter. The two stated constraints eliminate respectively all new $122$ and $112$ patterns. The insertion is unique because deleting the new letters recovers $w$ and the number of old letters before the last $M$ recovers $j$. For an empty parent there is precisely one allowed gap, and zero copies leave the word unchanged.

Write $r=r(w)$. For $m=1$, the old first repeat shifts one place to the right, with the same conclusion for the no-repeat sentinel. All $r$ insertions give new state $r+1$. For $m=2$, the first new letter is at position one and its second occurrence is at position $j+2$; the old prefix through $j$ is distinct. Thus the new states $2,\ldots,r+1$ each occur once. For $m\ge3$, the first repeat is at position two for all $r$ insertions. These are precisely the three transitions above. After processing $i$ symbols the state is at most $i+1$, even with zero multiplicities, so the matrix dimension does not truncate any reachable transitions. Induction from the empty word proves the formula.

For a row vector $v$, multiplication by $T_1$ shifts the entries and multiplies the old entry $v_r$ by $r$. Multiplication by $T_2$ is a suffix-sum pass, and $T_3$ sends the row to $(\sum_r rv_r)e_2^T$. Each update is $O(d)$ arithmetic operations. Moreover an insertion at the $i$th present letter has at most $i$ choices, so $N(m)\le d!$. These bounds concern the arithmetic operations, not the encoding cost of the input or bit complexity.

For example, the formula gives $N(2,1,2)=6$ and $N(1,2,1)=5$.

## Explicit block kernels

For a block of $b$ singleton letters, $T_1^b(r,s)=r(r+1)\cdots(r+b-1)\mathbf1_{s=r+b}$, with the empty product equal to one. For a block of $b\ge1$ doubleton letters, the entry is zero unless $2\le s\le r+b$; in this range put $q=r+b-s$. Then
$$
T_2^b(r,s)=\binom{b-1+q}{q}-\binom{b-1+q}{q-r}.
$$
Here a binomial coefficient is zero when its lower index is negative or exceeds the upper index. These formulas are used for reachable states, with $r+b\le d+1$.

To prove the doubleton formula, let the old and new heights be $h=r-1$ and $h'=s-1$. Each transition consists of one up-step followed by $h+1-h'$ down-steps. Grouping by up-steps bijects the $b$ transitions to lattice paths with $b$ up-steps, $q$ down-steps and all heights after the first step at least one. Delete the initial up-step and shift down by one. The remaining paths go from height $r-1$ to $s-2$, with $b-1$ up-steps and $q$ down-steps, staying nonnegative. There are $\binom{b-1+q}{q}$ unrestricted paths. Reflection through height $-1$ up to the first visit there sends each bad path bijectively to one starting at $-r-1$, ending at $s-2$, and having $q-r$ down-steps. Subtraction gives the formula.

Every $T_3$ resets the state to two, with weight equal to the old state. Thus the full product can also be expressed as a finite sum of rising factorials, ballot numbers and reset weights along block endpoints. The all-singleton, all-doubleton and all-large specializations recover respectively $d!$, the Catalan number $C_d$, and (for $d\ge1$) $2^{d-1}$, the cases already known.

## Generating functions

For independent formal variables $z_1,\ldots,z_d$, summing the enumeration theorem over each multiplicity gives
$$
G_d(z_1,\ldots,z_d)=
e_1^T\prod_{i=1}^{d}
\left(I+z_iT_1+z_i^2T_2+\frac{z_i^3}{1-z_i}T_3\right)\mathbf1.
$$
This is the fully multivariate ordinary generating function, with coefficient of $\prod_i z_i^{m_i}$ equal to $N(m)$. For words on a $d$-letter alphabet, set all $z_i=z$ to obtain the ordinary generating function by length in the question of Burstein and Mansour [1].

For ordered positive integers $a_1<\cdots<a_d$, let $c_A(n,\ell)$ count avoiding compositions of $n$ into $\ell$ parts from $A$. Then
$$
\sum_{n,\ell\ge0}c_A(n,\ell)x^ny^\ell
=G_d(x^{a_1}y,\ldots,x^{a_d}y).
$$
For an infinite alphabet $A$ of positive integers, the same expression is understood as a coefficientwise limit of its finite truncations: parts greater than $n$ cannot affect the coefficient of $x^n$.

The reduced multivariate denominator of $G_d$ is exactly $\prod_i(1-z_i)$. Indeed multiply by this product to obtain a polynomial numerator $P$, using the factors
$$
(1-z_i)I+z_i(1-z_i)T_1+z_i^2(1-z_i)T_2+z_i^3T_3.
$$
Specializing every $z_j=0$ for $j\ne i$ gives $G_d=1/(1-z_i)$ and therefore $P=1$. If $1-z_i$ divided $P$ it would divide the specialized constant one, a contradiction. This proves the assertion in independent variables; a univariate specialization may have cancellations.

## Asymptotic consequences

Write $c_A(n)=\sum_\ell c_A(n,\ell)$ for a finite nonempty positive integer alphabet with $g=\gcd(a_1,\ldots,a_d)$. For $d\ge2$,
$$
c_A(n)=\frac{2^{d-1}g}{(d-1)!\prod_i a_i}\,n^{d-1}
+O(n^{d-2})
$$
as $n\to\infty$ through multiples of $g$, and $c_A(n)=0$ off that congruence. For $d=1$ the count is exactly one or zero according as $a_1$ divides $n$ or not.

First take $g=1$. In the product for $G_d(x^{a_1},\ldots,x^{a_d})$, the pole of order $d$ at one comes only from choosing the $T_3$ term in every factor. Hence
$$
\lim_{x\to1}(1-x)^dG_d(x^{a_1},\ldots,x^{a_d})
=\frac{2^{d-1}}{\prod_i a_i}.
$$
All other root-of-unity poles have order at most $d-1$, because no other root is simultaneously an $a_i$th root for every $i$. Partial fractions give the claimed leading coefficient and error. The general case follows on dividing every part by $g$ and replacing $n$ by $n/g$.

For unrestricted positive integer parts, write $c(n)=c_{\mathbb N}(n)$ and let
$$
D=\left\lfloor\frac{\sqrt{8n+1}-1}{2}\right\rfloor.
$$
Every composition of $n$ has at most $D$ distinct parts. Each fixed multiset has at most $D!$ avoiding orders, by the insertion bound, and there are $p(n)$ partitions of $n$. On the other hand, writing $R=n-D(D+1)/2\ge0$, the distinct parts $1,2,\ldots,D-1,D+R$ give $D!$ avoiding orders for $n\ge1$. Consequently
$$
D!\le c(n)\le p(n)D!.
$$
For $x=e^{-1/\sqrt n}$, the Euler partition product satisfies
$$
\log p(n)\le \sqrt n+
\sum_{k\ge1}\frac{1}{k(e^{k/\sqrt n}-1)}
\le (1+\zeta(2))\sqrt n .
$$
Stirling's formula and $D=\sqrt{2n}+O(1)$ now give
$$
\boxed{\log c(n)=2^{-1/2}\sqrt n\log n+O(\sqrt n).}
$$

## Related work

The transfer matrices use the first-repetition generating tree and largest-letter insertion constraints already developed by Bruner [4], and extend its level-dependent succession rules to arbitrary ordered multiplicities. General finite automata for word avoidance [5] and insertion enumeration schemes for repeated letters [6] are earlier methods. Jelínek, Mansour, Ramírez and Shattuck [7, Appendix 2] classify pattern-pair equivalences and report the numerical value $c(25)=57556$ for this pair; our product reproduces that value. We add the explicit mixed-multiplicity enumeration and weighted product, not the earlier numerical observation, uniform counts or the general enumeration methodology.

## References

1. Alexander Burstein and Toufik Mansour. *Words restricted by patterns with at most 2 distinct letters*. Electronic Journal of Combinatorics 9(2), R3 (2002). [arXiv:math/0110056](https://arxiv.org/abs/math/0110056) (2001); [journal article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i2r3).
2. Silvia Heubach and Toufik Mansour. *Avoiding patterns of length three in compositions and multiset permutations*. Advances in Applied Mathematics 36(2), 156–174 (2006). [DOI:10.1016/j.aam.2005.06.005](https://doi.org/10.1016/j.aam.2005.06.005); [author manuscript](https://www.calstatela.edu/sites/default/files/compsrestrpattern3.pdf).
3. Marie-Louise Lackner. *Restricted permutations on multisets*. Diploma thesis, TU Wien (2011). [Institutional repository](https://repositum.tuwien.at/retrieve/18683).
4. Marie-Louise Bruner. *On restricted permutations on regular multisets* (2013). [arXiv:1306.4781v1](https://arxiv.org/abs/1306.4781v1).
5. Petter Brändén and Toufik Mansour. *Finite automata and pattern avoidance in words*. Journal of Combinatorial Theory, Series A 110, 127–145 (2005). [DOI:10.1016/j.jcta.2004.10.007](https://doi.org/10.1016/j.jcta.2004.10.007); [arXiv:math/0309269](https://arxiv.org/abs/math/0309269).
6. Lara Pudwell. *Enumeration schemes for words avoiding patterns with repeated letters*. Integers 8, A40 (2008). [Author manuscript](https://faculty.valpo.edu/lpudwell/papers/pudwell_enumeration_schemes_web.pdf).
7. Vít Jelínek, Toufik Mansour, José L. Ramírez and Mark Shattuck. *Avoiding a pair of patterns in multisets and compositions*. Advances in Applied Mathematics 133, 102286 (2022). [DOI:10.1016/j.aam.2021.102286](https://doi.org/10.1016/j.aam.2021.102286); [arXiv:2111.06185v1](https://arxiv.org/abs/2111.06185v1).

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original questions, mathematical proof and related literature.
