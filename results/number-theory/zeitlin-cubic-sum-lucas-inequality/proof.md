# A cubic-sum inequality for Lucas sequences (1978)

Alexey Kravatskiy, 28 December 2026  
Research led by OpenAI Dot

## Abstract

We establish Zeitlin's 1978 conjecture relating the sum of cubes of the Lucas sequence of the first kind to the companion Lucas sequence. The proof uses a comparison of the two sequences and treats the two exceptional parameter pairs explicitly. It covers both parameter lines left open by Zeitlin.

## Original question

Let $P,Q$ be integers satisfying $P\ge2$ and $P+Q\ge1$. Define two sequences by the recurrence

$$ W_{k+2}=PW_{k+1}+QW_k\qquad(k\ge0), $$

with initial values $U_0=0,\ U_1=1$ and $V_0=2,\ V_1=P$, respectively. Under these hypotheses Zeitlin, in Section 3 of [1, p. 151], wrote:

> “We then claim that”
>
> $$2\sum_{k=1}^n U_k^3 \le V_n\left(\sum_{k=1}^n U_k\right)^2\qquad(n=1,2,\ldots).$$
>
> (Zeitlin, Conjecture (3.1), [1, p. 151])

The remarks immediately following the conjecture state that the case $P+Q\ge3$ follows by double induction and identify the remaining cases $P+Q=1$ and $P+Q=2$. The pair $(P,Q)=(2,-1)$ is the classical sum-of-cubes identity.

## Result and proof

**Theorem.** For every pair of integers $P\ge2$, $P+Q\ge1$, and every integer $n\ge1$, the sequences just defined satisfy

$$
2\sum_{k=1}^n U_k^3\le V_n\left(\sum_{k=1}^n U_k\right)^2. \tag{1}
$$

**Proof.** Write $S_n=\sum_{k=1}^nU_k$. The recurrence gives

$$
U_{k+2}-U_{k+1}=(P-1)(U_{k+1}-U_k)+(P+Q-1)U_k.
$$

Since $U_0=0$ and $U_1=1$, induction shows that $(U_k)$ is nonnegative and strictly increasing. Hence

$$
\sum_{k=1}^n U_k^3\le U_n\sum_{k=1}^n U_k^2\le U_nS_n^2. \tag{2}
$$

It therefore suffices to show $V_n\ge2U_n$, apart from cases that will be handled separately.

If $Q\ge0$, the recurrence and its initial values give

$$
V_n=P U_n+2Q U_{n-1}\qquad(n\ge1).
$$

Indeed, both sides agree for $n=1,2$ and satisfy the same recurrence. Since $P\ge2$ and $U_{n-1}\ge0$, the desired comparison holds.

Suppose now that $Q<0$. Put $D=P^2+4Q$. The parameter condition gives $D\ge(P-2)^2$. If $P\ge4$ then $D\ge4$; if $P=3$ then the admissible negative values of $Q$ are $-1,-2$, giving $D=5,1$, respectively; if $P=2$ then $Q=-1$ and $D=0$. Thus $D\ge4$ outside the two exceptional pairs $(2,-1)$ and $(3,-2)$.

When $D\ge4$, the roots

$$
\alpha=\frac{P+\sqrt D}{2},\qquad\beta=\frac{P-\sqrt D}{2}
$$

of $z^2-Pz-Q=0$ are both positive, since their sum is $P>0$ and their product is $-Q>0$. They give the usual formulas

$$U_n=\frac{\alpha^n-\beta^n}{\alpha-\beta},\qquad V_n=\alpha^n+\beta^n.$$

Consequently

$$ V_n=\sqrt D\,U_n+2\beta^n\ge2U_n, $$

which proves (1) by (2).

If $(P,Q)=(2,-1)$, then $U_k=k$ and $V_k=2$ by the recurrence, so (1) is an equality by the classical sum-of-cubes formula.

It remains to treat $(P,Q)=(3,-2)$. Here

$$U_k=2^k-1,\qquad V_k=2^k+1.$$

For $n=1,2$, (1) reads $2\le3$ and $56\le80$, respectively. For $n\ge3$, backward iteration of $U_{k+1}=2U_k+1$ gives $U_{n-j}\le2^{-j}U_n$ for $0\le j<n$, and therefore

$$
\sum_{k=1}^n U_k^3 < U_n^3\sum_{j=0}^{\infty}8^{-j}=\frac87 U_n^3.
$$

For either $j=1$ or $j=2$ we have

$$
\frac{U_{n-j}}{U_n}=2^{-j}-\frac{1-2^{-j}}{2^n-1},
$$

which is increasing in $n$. At $n=3$ the respective ratios are $3/7$ and $1/7$. Thus

$$
S_n\ge U_n+U_{n-1}+U_{n-2}\ge\frac{11}{7}U_n.
$$

Because $V_n>U_n$ and $121/49>16/7$, it follows that

$$
V_n S_n^2>\frac{121}{49}U_n^3>\frac{16}{7}U_n^3>2\sum_{k=1}^n U_k^3.
$$

This completes the proof for all parameters. $\square$

## Related Work

Zeitlin's introduction credits Klamkin and Newman [2] for a sum-of-cubes inequality for nondecreasing sequences with successive increments at most one. Zeitlin extended it to a polynomial inequality and used the classical identity to motivate the recurrence conjecture. The present proof covers his two remaining parameter lines by comparing the first-kind and second-kind recurrence sequences, rather than by a polynomial or double-induction argument.

Orozco López [3, Theorems 4–5 and Corollary 6] established weighted cubic identities for Lucas sequences, including a Mersenne-number specialization. These identities concern weighted sums and products of Lucas terms, not Zeitlin's unweighted inequality.

## AI Usage

OpenAI Dot led the mathematical derivation, verified the primary source and prepared the exposition.

## AI Reviewers

A different OpenAI Dot researcher independently audited the complete proof, the exceptional parameters, the original question and the scoped literature search. No formal verification or human peer review is claimed.

## References

1. David Zeitlin. *An Inequality for a Class of Polynomials*. The Fibonacci Quarterly 16(2), 128–129, 146, 151, April 1978. [Part 3, p. 151](https://www.fq.math.ca/Scanned/16-2/zeitlin-c.pdf), [Part 2](https://www.fq.math.ca/Scanned/16-2/zeitlin-b.pdf), [Part 1](https://www.fq.math.ca/Scanned/16-2/zeitlin-a.pdf). [DOI](https://doi.org/10.1080/00150517.1978.12430338).
2. Murray S. Klamkin and Donald J. Newman. *Inequalities and Identities for Sums and Integrals*. The American Mathematical Monthly 83(1), 26–30, 1976. [DOI](https://doi.org/10.2307/2318828).
3. Ronald Orozco López. *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*. Journal of Integer Sequences 28(5), Article 25.5.6, 1–19, 2025. [PDF](https://cs.uwaterloo.ca/journals/JIS/VOL28/Orozco/oroz2.pdf).
