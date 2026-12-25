# Priority correction (25 December 2026)

Scott Schubr, [*Growth orders of k-abelian equivalence classes*](https://research.luminaryoddities.org/LO-2026-0300/v/1), 30 November 2026 (DOI [10.5281/zenodo.24694427](https://doi.org/10.5281/zenodo.24694427)), already proved the full original Open Problem 8.1. His Theorem 1.1 and Sections 2–4 use the same maximum constant, normalized arborescence calculation, two-loop binomial band overlap and full-support interpolation; his Section 6 includes the ordinary abelian tests. His Theorems 2.1 and 5.1 go further. The note posted 23 December was an independent rediscovery, not a new solution or alternative proof. We retain the original number and exposition but exclude it from the count of new solutions.

# Original problem and results

Two words are $k$-abelian equivalent if the multiplicities of all factors of lengths at most $k$ agree. Karhumäki, Puzynina, Rao and Whiteland (Karhumäki et al. 2017, Open Problem 8.1) ask for which functions $f$ one can choose one word of each integer length $n$ with class size $\Theta(f(n))$. We fix the alphabet size $m$ and $k$ throughout. No monotonicity of $f$ or subsequence in $n$ is assumed.

Put $s=m^{k-1}$, $q=m^k$, $N=n-k+1$, and $\alpha=(q-s)/2$. The largest class has size $$M_{m,k}(n)\sim s^{\alpha-1}m^{q/2}
                      (2\pi N)^{-\alpha}m^N.                 \tag{1}$$ For $m,k\ge2$, the answer to the growth question is precisely the eventually positive functions $f(n)=O(m^n n^{-\alpha})$. The ordinary abelian and unary cases are given in Section 4. The distinct questions about the number of singleton classes are not addressed.

# The largest class

For $n\ge k$, a class is determined by the length-$(k-1)$ prefix and suffix, and the multiplicities $n_e$ of the length-$k$ factors. Indeed, the number of occurrences of a factor minus the sum of those of its one-letter right extensions is its suffix indicator, and similarly for prefixes. Thus both descriptions recover one another.

Regard the factors as the edges of the order-$(k-1)$ de Bruijn graph. Let $d_v$ be the outdegree with multiplicity. From the start, an ordered list of outgoing edge types at each vertex determines at most one walk. Hence the class size is bounded by the product of row multinomial coefficients. If every $n_e>0$, the exact last-exit tree formula, equivalently Proposition 4.7 of (Karhumäki et al. 2017), gives the product times $$\frac{\tau_z(\mathbf n)}{\prod_{v\ne z}d_v},$$ where $\tau_z$ is the edge-weighted arborescence count toward the terminal vertex $z$. To see the factor, choose one last labeled exit at each nonterminal vertex; these last exits form a tree toward $z$. For any such tree, ordering the remaining exits arbitrarily gives an Euler walk by degree balance and the last-exit condition. Forget the labels by dividing by the factorial of each multiplicity. For $k=1$ the formula is just multinomial.

Write $x_e=n_e/N$, $x_v=d_v/N$, and let $H(x)=\sum_v x_v H((x_e/x_v)_{e\ \text{out of}\ v})$ be the conditional entropy, with zero row terms omitted. The row multinomial product is at most $\exp(NH(x))$. Always $H(x)\le\log m$, and among balanced flows equality forces the uniform flow: every positive row has uniform exits, so its support is successor-closed, hence full. The uniform walk forgets its initial context after $k-1$ steps and has uniform stationary measure. Normalized imbalance is at most $1/N$, so compactness and continuity give a fixed entropy gap on types bounded away from uniform.

For types approaching uniform, Stirling’s formula gives $$\prod_v\binom{d_v}{(n_e)_{e\ \text{out of}\ v}}
 =(1+o(1))(2\pi N)^{-\alpha}
       \frac{\prod_v\sqrt{x_v}}{\prod_e\sqrt{x_e}}e^{NH(x)}.$$ The square-root ratio tends to $s^\alpha m^{q/2}$. The normalized tree factor tends to $1/s$: it is the terminal cofactor of $I-P$, with $P$ the normalized row transition matrix. At uniformity $P$ is doubly stochastic and its only nonzero eigenvalue is $1$, simple. Thus the principal cofactors are equal, and sum to $1$. For $s=1$ the empty cofactor is $1$.

For a matching lower bound, use $\lfloor N/q\rfloor$ copies of every edge and put the remainder on one unary loop. This is balanced and strongly connected for large $n$. The row probabilities differ from uniform by $O(1/N)$, so $N(\log m-H(x))=O(1/N)$ by the quadratic entropy expansion. This gives (1); any maximizing types must approach uniform by the entropy gap.

# Filling the small scales

For $m,k\ge2$, use two letters and words starting and ending in zero, with $r$ one-runs and $r+1$ zero-runs, every run of length at least $k-1$. There are $M_r=n-(2r+1)(k-1)$ excess letters. If $x$ of these are zeros, then the class has size $$F_r(x)=\binom{x+r}{r}\binom{M_r-x+r-1}{r-1}.            \tag{2}$$ Indeed, every length-$k$ factor has at most one transition. A shorter internal run would give a factor with two transitions, while the pure endpoint contexts enforce the same lower bound on the two endpoint runs. Each transition of a given direction contributes one instance of each one-transition factor of that direction, and the pure factors count the two excesses. The two compositions of run lengths therefore describe exactly the class.

Set $R=\lfloor n/(10^5k)\rfloor$. For large $n$, $\lfloor M_r/2\rfloor\ge n/3$ for $r\le R$. Using $r=1$ and $0\le x\le\lfloor M_1/2\rfloor$ gives all sizes up to $U_1=\lfloor M_1/2\rfloor+1$. For $2\le r\le R$, use $r\le x\le\lfloor M_r/2\rfloor$ and write $L_r,U_r$ for the corresponding endpoint sizes. The ratio of consecutive terms is $$\frac{x+r+1}{x+1}\cdot\frac{M_r-x}{M_r-x+r-1},$$ which lies between $1$ and $2$ in the indicated range. The first gap satisfies $L_2\le6n\le18U_1$. For $r\ge3$, $L_r\le4^r\binom{M_r-1}{r-1}$. The first factor of $U_{r-1}$ is at least $3^{-(r-1)}\binom{M_r-1}{r-1}$ by termwise comparison of the falling products, and the second is at least $(n/(3r))^{r-2}$. Thus $$\frac{U_{r-1}}{L_r}\ge
 \frac{(n/(3r))^{r-2}}{4^r3^{r-1}}\ge1 .$$ This covers all sizes up to $U_R$ within a factor 18. Finally $U_R\ge(n/(3R))^R\ge e^{c_k n}$ for some $c_k>0$. All run lengths in this construction are integral at every sufficiently large $n$.

# Filling the larger scales

For each $n$, now take $b$ copies of every edge other than one unary loop, and $N-(q-1)b$ copies of that loop, for every integer $b$ from $\lfloor\epsilon N\rfloor$ to $\lfloor N/q\rfloor$. They give closed Euler walks with a fixed start. At the first value, the normalized edge vector tends to a flow whose conditional entropy goes to zero as $\epsilon\downarrow0$. Choose $\epsilon>0$ so that the first class size is at most $e^{c_k n/2}$. The last class is as large as (1) asymptotically.

On this path all edge counts and degrees have positive linear lower bounds and change by bounded integers at each step. The ratio of consecutive class sizes and its reciprocal are bounded uniformly in $n$: the factorial ratios have cancelling total powers of $N$, and the positive homogeneous tree polynomial is comparable to $N^{s-1}$. Hence a first crossing gives a class within a bounded factor of any target between the endpoint sizes. Together with (2) this gives the full range. Targets at most a fixed multiple above the last size use the last class itself. Thus the proof works for arbitrary $f$ independently at every large $n$.

# Ordinary abelian classes and unary alphabets

For $m=1$ the class size is always one. For $m=2,k=1$ the sizes are exactly one binomial row. For each $f(n)$ find the least index $j\le\lfloor n/2\rfloor$ with $\binom nj\ge f(n)$. Test the ratios from the two neighboring coefficients to $f(n)$ in the two directions: $$\min\bigl\{\binom nj/f(n),\,f(n)/\binom n{j-1}\bigr\}.$$ Omit the lower term if $j=0$, and use $f(n)/M_{2,1}(n)$ if no such $j$ exists. Attainability is precisely that this test stays bounded. Gaps are genuine, even for any fixed $m\ge2$: $n^{3/2}$ lies between the sizes with one and with at least two minority letters.

For $k=1,m\ge3$, let $D=\log2-H_2(1/4)>0$, where $H_2$ is binary entropy with natural logarithms. Set $A=6/D$ and $T_n=\exp(A(\log n)^2)$. The full test is $f(n)=O(M_{m,1}(n))$ and, restricted to indices with $f(n)\le T_n$, $$\operatorname{dist}\left(\log f(n),
   \left\{j\log n-\sum_{i=1}^{m-1}\log(a_i!):
      \ a_i\in\mathbb Z_{\ge0},\
      j=\sum_i a_i\le\lceil3A\log n\rceil\right\}\right)=O(1).
                                                                    \tag{3}$$ The sparse score set has only $O_m((\log n)^{m-1})$ entries. To prove (3), take $n-j$ as the largest letter count. Any class of size $O(T_n)$ must have $j\le\lceil3A\log n\rceil$: its size is at least $\binom nj$, and $n-j\ge n/m$; binomial unimodality and $\binom{n}{j_0}\ge(n/j_0)^{j_0}$ at $j_0=\lceil3A\log n\rceil$ exclude larger $j$. In this sparse range the multinomial differs from $n^j/\prod_i a_i!$ by $1+o(1)$ uniformly. Conversely every score in (3) comes from those multiplicities.

For automatic coverage above $T_n$, use three letter counts $(n-j,v,j-v)$ with $\lceil3D^{-1}\log n\rceil\le j\le\lfloor n/10\rfloor$ and $\lceil j/4\rceil\le v\le\lfloor j/2\rfloor$. The band $\binom nj\binom jv$ has adjacent ratios at most 3, and its upper end is nondecreasing in $j$. Successive bands overlap for large $n$, since the ratio of a new lower end to the old upper end is at most $Cn\sqrt j e^{-Dj}<1$ by Stirling’s formula. The first lower end is below $T_n$, and the last upper end is exponentially large. The path of Section 3, now on one vertex with labeled loops, covers the remaining scales up to the largest multinomial. This proves (3) for every $f$, including those that cross the threshold infinitely often.

#### Related work.

The original paper’s Claim 4.1 gave selected polynomial and small-size examples. Its Proposition 4.7 is the classical last-exit formula, also related to Whittle’s transition-count formula (Whittle 1955). The same arguments already appeared in Schubr (2026), which our initial priority screen missed.

#### AI Usage.

OpenAI Dot developed the band overlap, balanced-type path, and ordinary abelian tests. It derived the maximum class constant from the normalized arborescence formula and checked the run-count formula in 221 cases by exact enumeration of binary words through length 13.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, the entropy and cofactor estimates, both interpolation arguments, and the sparse threshold and binomial-wing tests.





Karhumäki, Juhani, Svetlana Puzynina, Michaël Rao, and Markus A. Whiteland. 2017. “On Cardinalities of $k$-Abelian Equivalence Classes.” *Theoretical Computer Science* 658: 190–204. <https://doi.org/10.1016/j.tcs.2016.06.010>.





Whittle, Peter. 1955. “Some Distribution and Moment Formulae for the Markov Chain.” *Journal of the Royal Statistical Society: Series B* 17 (2): 235–42. <https://doi.org/10.1111/j.2517-6161.1955.tb00197.x>.




