# No positive universal parameter for a power-exponential inequality (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

**Abstract.** We disprove Conjecture 3.3 of Coronel and Huancas (2014) with an exact three-variable example. More generally, the proposed inequality holds for all admissible tuples in all dimensions at a fixed nonnegative parameter if and only if that parameter is zero.

## The conjecture
In [@ch2014, p. 8, Conjecture 3.3], Coronel and Huancas ask whether, for every positive integer $n$, every $x_1,\ldots,x_n\in(0,1]$, and every $r\in[0,e]$,
$$
 n\prod_{i=1}^{n} x_i^{r x_i}
 \ge \sum_{i=1}^{n}\left(\prod_{j=1}^{n}x_j\right)^{r x_i}.
 \tag{1}
$$
The conjecture extends a three-variable inequality posed for $r=1$ by Cîrtoaje [@cirtoaje2011, Conjecture 2.2]. We give a counterexample to (1) and determine the nonnegative parameters that work simultaneously in every dimension.

## An exact three-variable counterexample
Take
$$
 n=3,\qquad r=2,\qquad (x_1,x_2,x_3)=(1/16,1/2,1/2).
$$
The left-hand side of (1) is
$$
 3(2^{-4})^{1/8}(2^{-1})^1(2^{-1})^1
 =\frac34\,2^{-1/2}.
$$
Yet the first summand on the right-hand side is
$$
 (2^{-6})^{1/8}=2^{-3/4}.
$$
It already exceeds the entire left-hand side, because
$2^{-1/4}>3/4$, which follows on taking fourth powers from
$1/2>81/256$. All the stated hypotheses hold, including $2<e$.
Thus the conjecture is false.

## The universal parameter
**Theorem.**
For a fixed real $r\ge0$, inequality (1) holds for
all $n\ge1$ and all $x_1,\ldots,x_n\in(0,1]$ if and only if $r=0$.

**Proof.**
At $r=0$ both sides equal $n$. Fix $r>0$. For any $n\ge2$ take
$$
 x_1=\cdots=x_{n-1}=\varepsilon,\qquad x_n=e^{-1},
 \qquad 0<\varepsilon<1.
$$
As $\varepsilon$ decreases to zero, the left-hand side becomes
$$
 n\exp\!\left(r\big((n-1)\varepsilon\log\varepsilon-e^{-1}\big)\right)
 \longrightarrow ne^{-r/e}.
$$
The right-hand side is
$$
 (n-1)(\varepsilon^{n-1}e^{-1})^{r\varepsilon}
 +(\varepsilon^{n-1}e^{-1})^{r/e}
 \longrightarrow n-1.
$$
Here $\varepsilon\log\varepsilon\to0$, and the last summand tends to zero since $r>0$.

Choose an integer $n>1/(1-e^{-r/e})$. Then $ne^{-r/e}<n-1$.
The strict gap between the limits implies that the inequality fails for every sufficiently small strictly positive $\varepsilon$. This proves the theorem.
∎

For a fixed dimension $n\ge2$, the same limits give the necessary condition $r\le e\log(n/(n-1))$ for (1) to hold for every admissible tuple. We do not assert that this dimension-dependent condition is sufficient.

## Relation to the original results
An immediate consequence is that the all-dimensional $r=1$ inequality stated as Theorem 1.4 in [@ch2014, p. 2] is also false: take $n=4$ in the preceding limiting construction, since
$$
 \log(4/3)<1/3<1/e,
 \qquad\text{and hence}\qquad 4e^{-1/e}<3.
$$
This does not refute the three-variable $r=1$ Conjecture 2.2 of Cîrtoaje [@cirtoaje2011]. The theorem correction is a consequence of the present result, not a separate original-question claim.

Matejíčka [@matejicka2016, p. 1] identifies errors in Theorems~1.2 and 1.3, Lemma 3.1, and Conjectures~3.1 and 3.2 of [@ch2014], giving a counterexample for a cyclic sum of power-exponential terms. His subsequent papers [@matejicka2016remarks; @matejicka2017interesting; @matejicka2017next] analyze related cyclic expressions, with an $n$-th root of the product on the left and a cyclically permuted sum on the right. Those inequalities differ from the product expression (1); the result here addresses Conjecture 3.3 specifically.

## AI Usage
The mathematical construction and initial proof were developed by OpenAI Dot.
## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, the complete proof, and relevant prior work. No human or formal verification is claimed.

## References
