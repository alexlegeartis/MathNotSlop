# Original questions

Almira (Almira 2006), p. 73, asks whether an absolutely summable Müntz series with exponents decreasing to zero can have infinitely many zeros tending to zero, and whether the corresponding entire exponential sum can have infinitely many zeros. Both questions recur in his survey (Almira 2007), p. 192. We find positive real zeros in both cases.

> “Is it possible to find a series $\varphi(z)$ with a sequence of infinitely many zeros $(z_k)_{k=0}^\infty$ that converges to zero?” *Almira (2007), p. 192, repeating the 2006 closing question.*

In the same paper, Theorem 3(ii) states for nonnegative exponents containing $0$ that absence of a strictly increasing sequence in the compact set suffices for density whenever the exponent set is infinite. This statement needs a restriction at zero; indeed the proof’s step for positive exponents tending to zero assumes $K\setminus\{0\}$ compact. The survey’s Theorem 35(ii) repeats the unrestricted assertion, and its Step 3 repeats the extra assumption.



**Theorem 1**. *For every strictly decreasing sequence $p_j>0$ with $p_j\to0$, there are real $\ell^1$ coefficients $c_j$, not all zero, such that $\sum_j c_j z^{p_j}$ has infinitely many positive zeros tending to $0$. The entire sum $\sum_j c_j e^{-p_j t}$ has infinitely many positive zeros tending to infinity.*

*Let $K\subset[0,\infty)$ be infinite, countable, and compact. Then $$\overline{\operatorname{span}}\bigl(\{1\}\cup\{x^\lambda:\lambda\in\Lambda\}\bigr)=C(K)$$ for every infinite set $\Lambda\subset(0,\infty)$ if and only if $K$ has no strictly increasing infinite sequence and $0$ is absent or isolated in $K$.*





*Proof.* *Zeros at infinity.* For prescribed $(p_j)$, set $$b_j(t)=e^{-p_{2j}t}-e^{-p_{2j-1}t}\qquad(t\ge0).$$ Each $b_j$ vanishes at zero, lies in $(0,1)$ for $t>0$, and $b_i(t)/b_j(t)\to0$ as $t\to\infty$ when $i<j$. We construct positive $a_j$ and times $T_j$ inductively. Put $m_i=a_i b_i(T_i)$ once stage $i$ has been completed. At stage $j$, choose $$0<a_j\le 2^{-j},\qquad a_j\le2^{-j-2}m_i\quad(i<j).$$ Then choose $T_j>\max\{2^j,T_{j-1}+1\}$ (take $T_0=0$) so large that $\sum_{i<j}a_i b_i(T_j)\le a_j b_j(T_j)/4$. The ratio limit gives such a time. At each $T_j$, the later terms have total absolute value at most $m_j\sum_{i>j}2^{-i-2}\le m_j/4$. Thus the uniformly convergent sum $F(t)=\sum_j(-1)^j a_j b_j(t)$ has alternating signs at the $T_j$. There is a root $\lambda_j\in(T_j,T_{j+1})$, and $\sum_j1/\lambda_j<\infty$. The same exponential sum defines an entire function of exponential type, by locally uniform convergence and the bound $2e^{p_1|t|}\sum_j a_j$. Substituting $t=-\log z$ gives the requested series and zeros on $(0,1)$. Its coefficients sum to zero because each pair does.

*The increasing-sequence obstruction.* If positive points $x_j\in K$ increase strictly to $L>0$, apply the preceding construction with $p_j=\log(L/x_j)$. The nonzero signed measure assigning mass $(-1)^j a_j$ to $x_{2j}$ and its negative to $x_{2j-1}$ has Mellin transform $L^tF(t)$, an entire function of exponential type. Its mass is zero and its positive real zeros $\lambda_j$ annihilate the monomials. Thus even adjoining the constant does not give density.

*The obstruction at zero.* Suppose $K$ contains positive points approaching zero. Then $Q=\{-\log x:x\in K\cap(0,1)\}$ is unbounded. At stage $j$ choose $a_j$ as before, and choose $q_{2j-1}\in Q$ larger than all previous $q_i$. Choose $T_j>0$ below $2^{-j}$ and, for $j>1$, below $T_{j-1}/2$, so small that $$e^{-q_{2j-1}T_j}\ge3/4,\qquad
 \sum_{i<j}a_i b_i(T_j)\le a_j/8.$$ Here each old $b_i$ vanishes at zero. Now choose $q_{2j}\in Q$ with $q_{2j}>q_{2j-1}$ and $e^{-q_{2j}T_j}\le1/4$. Set $b_j(t)=e^{-q_{2j-1}t}-e^{-q_{2j}t}$ and $m_j=a_j b_j(T_j)\ge a_j/2$. Again the old and future terms have absolute sums at most $m_j/4$ each at $T_j$. The new $F(t)=\sum_j(-1)^j a_j b_j(t)$ consequently has positive zeros between successive $T_j$ tending to zero. The nonzero signed masses on $e^{-q_{2j-1}},e^{-q_{2j}}$ are $(-1)^j a_j$ and $-(-1)^j a_j$; they annihilate the constant and all monomials with these exponents. In particular $K=\{0\}\cup\{1/n:n\ge1\}$ is a counterexample to the unrestricted printed statement.

*Sufficiency.* Suppose neither obstruction holds, and let a finite signed measure on $K$ annihilate the monomials and the constant. It is atomic by countability. If $\Lambda$ is unbounded, among the positive points with nonzero atomic mass, if any, there is a greatest point $x_*$. Otherwise one could choose a strictly increasing sequence in that set. Divide the annihilation equations by $x_*^\lambda$ along $\lambda\to\infty$ in $\Lambda$. Dominated convergence forces the mass at $x_*$ to be zero, a contradiction. If $\Lambda$ is bounded, the Mellin transform of the restriction to $K\setminus\{0\}$ is entire because that set is compact and bounded away from zero. The identity theorem applies, even if the exponents accumulate at zero. Evaluating at integers and using polynomial density gives zero measure on the positive part. In either case the constant then kills any mass at zero, and the density claim follows by duality. ◻



#### Scope and related work.

We do not classify each prescribed pair $(K,\Lambda)$. A 2026 MathOverflow question (bm3253 2026) asks about that stronger problem on increasing sequences converging to $1$. A Left to Solve result under statement review (Left to Solve 2026) checks existence of one support with both a sparse complete system and a sparse incomplete one. The arbitrary-support non-density results here concern different quantifiers and do not assert the separate sparse-density result. Almira’s sufficient arguments, where their hypotheses hold, are credited above.

# AI Usage

An OpenAI research agent derived the paired-exponential proof and its arbitrary-support consequence, and prepared this note.

# AI Reviewers

A separate OpenAI research agent verified both original zero-set constructions, detected the missing zero-isolation hypothesis in the printed theorem, and independently derived the endpoint obstruction.





Almira, José M. 2006. “On Müntz Theorem for Countable Compact Sets.” *Bulletin of the Belgian Mathematical Society – Simon Stevin* 13 (1): 69–73. <https://doi.org/10.36045/bbms/1148059333>.





———. 2007. “Müntz Type Theorems I.” *Surveys in Approximation Theory* 3: 152–94. <https://arxiv.org/abs/0710.3570>.





bm3253. 2026. “Müntz–Szász Theorem on Countable Compact Sets.” MathOverflow Question 512090. <https://mathoverflow.net/questions/512090/>.





Left to Solve. 2026. “Müntz–Szász Theorem on Countable Compact Sets.” <https://lefttosolve.com/p/mo-512090>.




