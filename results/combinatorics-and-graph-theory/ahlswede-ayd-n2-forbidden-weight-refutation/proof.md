# Counterexamples to the forbidden-weight conjecture for linear hyperplanes (2003)

Ahlswede, Aydinian and Khachatrian conjectured that a linear hyperplane avoiding all vertices of the Boolean cube of weight n−2 contains at most 11·2^(n−6) vertices. We give counterexamples for every even dimension from six to sixteen and determine exactly the maximum when all normal coefficients are nonzero. We also obtain the unrestricted exact values 15 and 35 in dimensions six and seven.

## Question
For positive integers $n,w$, denote by $E(n,w)$ the set of binary vectors of length $n$ and weight $w$. Let $F_S(n,w)$ be the largest possible number of binary vectors in a real linear hyperplane through the origin which contains no vector of $E(n,w)$. Ahlswede, Aydinian and Khachatrian [Ahlswede–Aydinian–Khachatrian (2003), Conjecture 5.4](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/172.pdf), repeated in [Ahlswede–Aydinian–Khachatrian (2005), p. 161, Conjecture 2](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/180.pdf), conjectured

> **Conjecture 5.4.**

$$
 F_S(n,n-2)=11\cdot 2^{n-6},\qquad n\ge6.
$$
Their proposed hyperplane is $2x_1-x_2-x_3-x_4-x_5-x_6=0$. It does have the stated number of binary vertices and avoids the prohibited layer; the upper bound is the issue. The problem differs from the adjacent weight-two conjecture and the weight-$(n-1)$ problem discussed by Miklós [Miklós (2008)](https://doi.org/10.1007/978-3-540-77200-2_7).

## Counterexamples and the nonzero-normal optimum
Write a hyperplane as $\sum_i a_i x_i=0$ with nonzero normal vector $a$, and set $T=\sum_i a_i$. A binary vector of weight $n-2$ omits two positions. Therefore the hyperplane avoids this weight if and only if
$$
 T\ne a_i+a_j\quad(i\ne j).
$$

For even $n=2r\ge6$, take $r+1$ copies of $+1$, $r-2$ copies of $-1$, and one $-2$. Their sum is $1$, while no pair of coefficients sums to $1$, so the prohibited weight is avoided. Flipping the negative coordinates transforms the equation into one with $2r-1$ unit coefficients and one coefficient $2$, with target $r$. Thus the number of binary solutions is
$$
 \binom{2r-1}{r}+\binom{2r-1}{r-2}
 =\binom{2r}{r-1}.
$$
It strictly exceeds $11\cdot2^{n-6}$ in each of the even dimensions $n=6,8,10,12,14,16$: the respective constructed counts are $15,56,210,792,3003,11440$, while the conjectured counts are $11,44,176,704,2816,11264$.

For completeness, this is the exact optimum among hyperplanes with every normal coefficient nonzero in even dimensions. Indeed, the authors' own unequal-absolute-coefficients bound [Ahlswede–Aydinian–Khachatrian (2005), p. 158, Lemma 3](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/180.pdf) gives at most $\binom{n}{(n-2)/2}$ binary solutions whenever two coefficient absolute values differ. When all absolute values coincide, scale them to $+1$ and $-1$. If the two signs occur $p,q$ times, then there are $\binom{p+q}{p}$ zero-sum subsets by Vandermonde's identity. Avoiding weight $2r-2$ forces $\min(p,q)\le r-2$, since otherwise one could choose $r-1$ of each sign. Hence the number of solutions is at most $\binom{2r}{r-2}<\binom{2r}{r-1}$.

For odd $n=2r+1\ge7$, take $r+1$ coefficients $+1$ and $r$ coefficients $-1$. Every zero-sum subset has even size, so the forbidden odd weight is absent, and the number of solutions is $\binom{2r+1}{r}$. This is already the standard odd-weight lower bound stated by the authors [Ahlswede–Aydinian–Khachatrian (2005), p. 161](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/180.pdf); it is not a new construction. It also attains the nonzero-normal optimum: flipping negative coordinates of any all-nonzero normal gives strictly positive weights, whose equal-sum solution family is an antichain, and Sperner's theorem bounds its size by the central binomial coefficient. Thus the exact optimum with all normal coefficients nonzero is
$$
 \begin{cases}
 \binom{n}{n/2-1}, & n\text{ even},\\
 \binom{n}{\lfloor n/2\rfloor}, & n\text{ odd}.
 \end{cases}
$$

## Two unrestricted exact values
We now allow zero coefficients. Suppose $z$ coefficients vanish and the remaining $k=n-z$ are nonzero. Each zero-sum subset of the $k$ active positions contributes $2^z$ binary solutions in total. An active zero-sum subset of size $j$ is forbidden whenever $0\le n-2-j\le z$, since it could be padded to size $n-2$ using zero coefficients. In particular $z\le n-3$ because the empty active subset is always a solution. Nonempty active zero-sum subsets cannot be singletons.

We will use the observation that the zero-sum pairs on the active positions form a bipartite graph, between positive and negative coefficients. If any two of these pairs are disjoint, their union is a zero-sum four-set. Whenever such a four-set is forbidden, the pairs are pairwise intersecting, hence form a star, with at most $k-1$ edges: three pairwise incident edges without a common endpoint would form a triangle, impossible in a bipartite graph.

For $n=6$, the nonzero-normal bound is $15$, attained above. If $z=1$, then $k=5$, and active zero-sum subsets of sizes three and four are forbidden. If the full active five-set sums to zero, there cannot be a zero-sum pair, since its complement would be a zero-sum triple. In that case there are just the empty and full active sets. Otherwise the only possible nonempty active solutions are pairs. By the observation above there are at most four, giving at most five active solutions including the empty set. Multiplying by two gives at most ten solutions in either case. For $z=2$ or $3$, every nonempty active zero-sum subset can be padded to size four, so only the empty active set is possible. There are at most $2^3=8$ solutions in these cases. Hence
$$
 F_S(6,4)=15.
$$

For $n=7$, the nonzero-normal optimum is $35$, attained above. If $z=1$, $k=6$, and active weights four and five are forbidden. If two absolute coefficients differ, the previous lemma [Ahlswede–Aydinian–Khachatrian (2005), p. 158](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/180.pdf) bounds the active solutions by $\binom{6}{2}=15$. If all absolute coefficients are equal, avoiding active weight four forces the smaller sign class to have size at most one, so at most six active solutions exist. Multiplying by two gives at most thirty. If $z=2$, $k=5$, and active weights three, four and five are forbidden. Only the empty set and at most four zero-sum pairs remain, for at most $5\cdot4=20$ total solutions. If $z=3$ or $4$, only the empty active solution is permitted, giving at most sixteen total. Consequently
$$
 F_S(7,5)=35.
$$

The conjectured universal equality is therefore false, even in several even orders. The exact unrestricted values for arbitrary $n$ are not determined here.

## Related Work

The extremal-chain and unequal-coefficient bounds used above are from the authors' 2005 paper. Miklós (2008) considers a different forbidden layer. The counterexamples and the unrestricted exact small-order values are the contribution of this note.

## AI Usage

OpenAI Dot developed the even-normal construction and the exact six- and seven-dimensional upper bounds.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original source statements, mathematical proof and scoped priority on December 28. No human peer review or Lean formalization is claimed.
