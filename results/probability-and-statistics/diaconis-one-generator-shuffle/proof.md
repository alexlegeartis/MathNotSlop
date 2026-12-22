#### Original question.

In Section 5, Question 3, Diaconis (Diaconis 2013) specifies the transposition and the $n$-cycle on an odd deck, records mixing of order $n^3\log n$, and asks:

> Is there a choice of $\sigma$ to be added that appreciably speeds this up?

We answer this example, not the general optimization of a generating set or the question of cutoff.



**Theorem 1**. *Let $n\geq3$ be odd, $t=(0\,1)$, $c(x)=x+1$, and $d(x)=2x$ on $\mathbb Z/n\mathbb Z$. The walk on $S_n$ which chooses one of $t,c,d$ uniformly at each step has total-variation mixing time $O(n\log^3 n)$. The same bound holds with ordinary laziness or with inverses also offered, and more generally when the probabilities of $t,c,d$ are bounded below independently of $n$. Every walk with a bounded number of offered moves needs $\Omega(n\log n)$ steps.*





*Proof.* Compose permutations right to left. Write $T_j=(0\,j)$. For $b\in\{0,1\}$ and all relevant indices, $$c^{2r+b}=d c^r d^{-1}c^b,\qquad
 T_{2r}=dT_r d^{-1},\qquad
 T_{2r+1}=t c dT_r d^{-1}c^{-1}t\quad(r\geq1).$$ In the last identity $c$ moves the left endpoint from $0$ to $1$, and conjugating by $t$ moves it back. Starting with $T_1=t$ and taking binary expansions, these identities express $c^a$ and $T_j$ with $O(\log n)$ letters. Since $(a\,b)=c^a T_{b-a\bmod n}c^{-a}$, every transposition has length at most $L=12(1+\lfloor\log_2 n\rfloor)$ in $\{t,c,c^{-1},d,d^{-1}\}$.

Let $P$ be the forward shuffle operator and put $M=(P^4)^*P^4$. The probability with which $M$ offers each of $c,d,t$ and their inverses is bounded below by $3^{-8}$ in the uniform case. Indeed, its increments include $A^{-1}B$ for any two forward words $A,B$ of length four. Use the following words: $$\begin{array}{c|c|c}
 A^{-1}B&A&B\\ \hline
 c&t c^2 d&t d c^2\\
 d&t c^2 d&t d c d\\
 t&t^2 d c&c^2 d t
\end{array}$$ The checks use only $dc=c^2d$ and $t^2=1$. With other fixed probabilities the same lower bound holds with an absolute constant depending on their common lower bound.

Let $R$ be the self-adjoint random-transposition operator that chooses two independent uniform positions, allowing equality. Along a word of length at most $L$ the squared change of a function is at most the sum of its individual squared changes times $L$, by Cauchy–Schwarz. After averaging under the uniform distribution $U$, translation invariance and the preceding increment bound give the Dirichlet-form comparison (Diaconis and Saloff-Coste 1993) $$\langle f,(I-R)f\rangle_U
 \le A\langle f,(I-M)f\rangle_U,\qquad A=3^8L^2$$ for the uniform forward walk. The same comparison holds with $A=O(L^2)$ for the other stated conventions.

For completeness, this comparison also controls the directed shuffle. On the orthogonal complement of the constants let $\mu_i,r_i$ be the decreasing eigenvalues of $M,R$, respectively. The min–max principle gives $1-\mu_i\ge(1-r_i)/A$. With $B=P^4|_{\mathbf 1^\perp}$, Schatten Hölder yields $\|B^k\|_{\mathrm{HS}}^2\le\|B\|_{S_{2k}}^{2k}=\sum_i\mu_i^k$. The squared Hilbert–Schmidt norm here equals the squared $L^2(U)$ distance of the density at time $4k$ from $1$: all rows of a group walk are translates. Put $q_i=(3+r_i)/4$. Since $q_i\in[1/2,1]$ and $-\log q_i\le(1-r_i)/2$, $$\left\|\frac{P^{4k}(x,\cdot)}{U}-1\right\|_{2,U}^2
 \le \sum_i e^{-k(1-r_i)/A}
 \le \sum_i q_i^{\,2\lfloor k/A\rfloor}.$$

The classical squared spectral-sum estimate for $R$ is $\sum_i r_i^{2m}\le1/8$ for $m\ge C n\log n$ with $C$ sufficiently large (Diaconis and Shahshahani 1981, Lemma 14 and proof of Theorem 1). It also gives $\sum_i q_i^{2s}\le1/4$ for $s$ at a sufficiently large multiple of $n\log n$. In fact, for $r_i\ge1/2$, $q_i^{2s}\le r_i^{s/4}\le r_i^{2\lfloor s/8\rfloor}$; the remaining summands total at most $n!(7/8)^{2s}$. Taking $k$ of order $A n\log n$ gives total-variation distance at most $1/4$, since it is at most half the $L^2$ distance.

Finally, with at most $h$ offered moves there are at most $h^k$ reachable permutations in $k$ steps. Thus total variation is at least $1-h^k/n!$, giving the claimed lower bound for bounded $h$. ◻



# Related Work

The affine shifts already occur in walks on a single cyclic coordinate (Chung, Diaconis, and Graham 1987). Here the logarithmic words for transpositions transfer mixing on the full permutation group. The proof uses the classical word comparison of Diaconis and Saloff-Coste (Diaconis and Saloff-Coste 1993) and the random-transposition estimate of Diaconis and Shahshahani (Diaconis and Shahshahani 1981). The result does not determine the sharp mixing time.

# AI Usage

An OpenAI research agent selected the doubling permutation, derived the logarithmic words for arbitrary transpositions, and combined a Dirichlet-form comparison with a singular-value bound for the directed shuffle.

# AI Reviewers

An independent OpenAI research agent checked the original question, the word comparison, and the spectral transfer, and supplied the equal-length-word argument for the forward walk without holding.





Chung, Fan R. K., Persi Diaconis, and Ronald L. Graham. 1987. “Random Walks Arising in Random Number Generation.” *Annals of Probability* 15 (3): 1148–65. <https://fanchung.ucsd.edu/mypaps/fanpap/88walks.pdf>.





Diaconis, Persi. 2013. “Some Things We’ve Learned about Markov Chain Monte Carlo.” *Bernoulli* 19 (4): 1294–1305. <https://doi.org/10.3150/12-BEJSP09>.





Diaconis, Persi, and Laurent Saloff-Coste. 1993. “Comparison Techniques for Random Walk on Finite Groups.” *Annals of Probability* 21 (4): 2131–56. <https://doi.org/10.1214/aop/1176989013>.





Diaconis, Persi, and Mehrdad Shahshahani. 1981. “Generating a Random Permutation with Random Transpositions.” *Zeitschrift für Wahrscheinlichkeitstheorie Und Verwandte Gebiete* 57: 159–79. <https://doi.org/10.1007/BF00535487>.




