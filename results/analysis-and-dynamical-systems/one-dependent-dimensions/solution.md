# One-Dependent Binary Processes Beyond Finite Windows

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We construct a stationary one-dependent binary process of every prescribed minimal representation dimension $m\ge3$, with all words of positive probability, that cannot be obtained from any fixed finite window of independent samples. In fact no finite window of a finitely dependent stationary Markov chain on any state space suffices. The construction makes the normalized run probabilities oscillate at an irrational frequency. Independence of distant Markov states would force a compact positive operator with infinitely many peripheral eigenvalues. We also construct processes with a shortest forbidden word of length exactly $m$, both inside and outside the class of two-block factors.

## 1. The questions

Write $[w]$ for the probability of a finite binary word in a stationary process on $\mathbb Z$, and $r_n=[1^n]$, including $r_0=1$. A process is $d$-dependent if its past through time $j$ is independent of its future from time $j+d+1$, for all $j$. An $m$-block factor means a process with the law of $X_i=f(U_i,\ldots,U_{i+m-1})$ for independent identically distributed inputs.

In de Valk's notation [1, pp. 123, 143], a finite-dimensional Hilbert space representation consists of real matrices $A_0,A_1$ and column vectors $x,y$ satisfying

$$
x^{\mathsf T}y=1,\qquad A_0+A_1=yx^{\mathsf T},\qquad
 [w]=x^{\mathsf T}A_{w_1}\cdots A_{w_n}y .
$$

Conversely, nonnegative values for all words under the two algebraic identities define a stationary one-dependent process. Indeed, summing out a letter inserts $yx^{\mathsf T}$, giving consistency at the ends and independence across a gap. Extension from the consistent finite laws gives the process. The least possible dimension is the *minimal dimension*. It is at least the rank of any finite submatrix of the Hankel matrix $(r_{i+j})_{i,j\ge0}$, by factoring each entry as $(x^{\mathsf T}A_1^i)(A_1^j y)$.

**Theorem 1.** For every $m\ge3$ there is a stationary one-dependent binary process of minimal dimension $m$, with all words of positive probability, that is neither a finite-window observation of a finitely dependent stationary Markov chain nor a finite-window observation of any stationary finite-state Markov chain. In particular it is not a block factor of any finite length.

This answers the dimension question in de Valk [1, §7, p. 156, no. 10] negatively already for binary processes. It gives no. 3 and answers both parts of the broader question in the introduction [1, §12, p. 23, no. 20], including no. 8 on p. 156. Here a function of a Markov process means a fixed coordinatewise observation of a stationary chain on a general state space. Without a dependence restriction the answer is yes: the whole past through the current time is a stationary Markov state, and its last symbol recovers the process. For finitely dependent Markov chains the answer is no, even allowing a fixed finite window. The finite-state exclusion also supplies a binary one-dependent example for Drori's question about finite-dimensional linear representations and observations of Markov transitions [2, §5].

The separation of one-dependence from finite windows was proved by Burton, Goulet and Meester [3]. Holroyd and Liggett [4] obtained both the block-factor and finite-state exclusions for finitely dependent colorings. Irrational rotations as obstructions to finite hidden Markov representations occur in Jaeger's probability clock [5]. Here the rank-one operator is the *sum* of the letter operators, rather than a single reset letter. This enforces one-dependence. The argument for arbitrary hidden state spaces uses finite dependence of the hidden chain, not its cardinality.

## 2. A rotation with a rank-one sum

Fix $m\ge3$. In $\mathbb R\times\mathbb R^{m-1}$ take a vector $h$ of length $1/2$ with all coordinates positive. Write it as $h=(u,h_1,\ldots,h_{m-3})$, where $u\in\mathbb R^2$. Choose an angle $\theta$ with $\theta/\pi$ irrational, and distinct numbers $t_j\in(0,1)$. With $R_\theta$ the plane rotation set

$$
q=\frac1{20},\quad x=y=\frac{(1,h)^{\mathsf T}}{\sqrt{5/4}},\quad
 A_1=q\,\operatorname{diag}(1,R_\theta,t_1,\ldots,t_{m-3}),\quad
 A_0=yx^{\mathsf T}-A_1.
$$

Use the cone $C=\{(s,v):s\ge\|v\|_2\}$. The first letter matrix $A_1$ preserves its interior. For $(s,v)\in C$ with $s>0$, write $yx^{\mathsf T}(s,v)=c(1,h)$, where $c=(s+h\cdot v)/(5/4)\ge 2s/5$. The first coordinate of $A_0(s,v)$ exceeds its remaining Euclidean norm by at least

$$
c-qs-(c/2+qs)\ \ge\ s/5-2qs>0.
$$

Thus every word has positive probability, since $y$ is interior and $x^{\mathsf T}$ is positive on nonzero cone vectors.

The run probabilities now have the explicit form

$$
q^{-n}r_n=\frac45\left(1+\|u\|_2^2\cos(n\theta)
                         +\sum_{j=1}^{m-3} h_j^2 t_j^n\right).
$$

This is a linear combination of $m$ distinct exponentials with nonzero coefficients. The leading $m$-by-$m$ Hankel matrix of $r_n$ is a Vandermonde matrix on the bases $q,qe^{i\theta},qe^{-i\theta},qt_j$, times an invertible diagonal matrix, times the transpose of the Vandermonde matrix. Hence the minimal dimension is $m$.

## 3. An obstruction from long runs

**Lemma 2.** Let $\nu$ be a probability measure and $V$ an integral operator on $L^2(\nu)$ with a bounded nonnegative kernel. Suppose

$$
b_n=\int V^n\mathbf1\,d\nu
$$

is bounded. For every complex number $\zeta$ of modulus one that is not a root of unity,

$$
\lim_{N\to\infty}\frac1N\sum_{n=0}^{N-1}\zeta^{-n} b_n=0 .
$$

*Proof.* If the kernel is bounded by $M$, positivity at the two ends gives

$$
|V^{n+2}g|\le M^2 b_n\|g\|_1\mathbf1 .
$$

Thus the powers are uniformly bounded on $L^2$. The operator is compact since its kernel is square integrable.

If the asserted limit fails, take a subsequence on which the scalar averages have a nonzero limit. Passing to a weakly convergent subsequence in the complex Hilbert space gives

$$
f=\mathop{\rm weak\!-\!lim}_{N}\frac1N\sum_{n<N}\zeta^{-n}V^n\mathbf1,
 \qquad Vf=\zeta f,\qquad \int f\,d\nu\ne0.
$$

The eigenvalue identity follows by shifting the sum, since endpoint terms divided by $N$ tend to zero. In particular $V|f|\ge |f|$. Likewise the unweighted averages of $(V^*)^n\mathbf1$ have a weak limit along a subsequence, say $\eta\ge0$, with $V^*\eta=\eta$. Since $V^n|f|\ge |f|$, we have $\int\eta|f|\,d\nu\ge\int |f|\,d\nu>0$.

On $E=\{\eta>0\}$ it follows that $V|f|=|f|$ almost everywhere, by integrating the nonnegative difference against $\eta$. Also $V\mathbf1_{E^c}=0$ there, by the same integration. Thus on $E$ the kernel ignores $E^c$. Denote its restriction to $E\times E$ by $K$. For almost every $s\in E$ with $f(s)\ne0$, equality in the triangle inequality for $\int_E K(s,t)f(t)\,d\nu(t)$ gives

$$
\frac{f(t)}{|f(t)|}=\zeta\,\frac{f(s)}{|f(s)|}
 \quad\text{for }K(s,t)|f(t)|\,d\nu(t)\text{-almost every }t .
$$

At $f(s)=0$ the latter measure has mass zero. Consequently each function $|f|(f/|f|)^j$ on $E$, defined as zero at the zeros of $f$, is a nonzero eigenvector of the restricted operator with eigenvalue $\zeta^j$, for every $j\ge1$. This contradicts compactness, since these eigenvalues are distinct and have modulus one. □

*Proof of Theorem 1.* Suppose first that $X_i$ is a measurable function of the transition $(Z_i,Z_{i+1})$ of a stationary Markov chain with stationary law $\nu$. A finite window of states reduces to this case by taking consecutive overlapping tuples as the new states. A window of length one can just ignore the final state. Such recoding preserves finite dependence when present, possibly with a larger range, and preserves finiteness of the state space when present.

In the finitely dependent case choose $D$ larger than the dependence range of $Z$, so $Z_0$ and $Z_D$ are independent. The measure

$$
\Pr\big((Z_0,Z_D)\in\cdot,\ X_0=\cdots=X_{D-1}=1\big)
$$

is then dominated by $\nu\otimes\nu$. In the finite-state case use $D=1$ and discard states of zero stationary mass. The same measure has bounded density, since every remaining atom of $\nu\otimes\nu$ has positive mass. In either case denote the density by $W$. By the Markov property,

$$
r_{Dn}=\int B^n\mathbf1\,d\nu,\qquad
 (Bg)(s)=\int W(s,t)g(t)\,d\nu(t).
$$

Indeed $Bg(Z_0)$ is the conditional expectation of the run indicator of length $D$ times $g(Z_D)$ given $Z_0$; iterate at consecutive multiples of $D$. The same argument allows independent randomization of the observed symbols given the transitions.

Apply Lemma 2 to $V=q^{-D}B$. Then $b_n=q^{-Dn}r_{Dn}$ is bounded, but its displayed formula in Section 2 gives a nonzero average against $\zeta^{-n}$ for $\zeta=e^{iD\theta}$: the limit is $2\|u\|_2^2/5$. This contradiction proves the theorem. □

## 4. A prescribed shortest forbidden word

A shortest forbidden word is a word of probability zero such that every shorter word has positive probability. This is the minimal zero-cylinder convention of [1, p. 143].

**Theorem 3.** For every $m\ge3$ there is a stationary one-dependent binary process of minimal dimension $m$ that is not a two-block factor and has $1^m$ as a shortest forbidden word. Two-block factors of minimal dimension $m$ exist for every $m\ge1$, both with $1^m$ as a shortest forbidden word and with no forbidden words.

This establishes nos. 4, 5 and 6 of [1, §7, p. 156], corresponding to nos. 17–19 on p. 23. We use the following two facts.

**Lemma 4.** For a stationary one-dependent binary process, $r_{m-1}>0=r_m$ implies minimal dimension $m$ and no shorter forbidden word.

*Proof.* The leading $m$-by-$m$ Hankel matrix is invertible: it has positive antidiagonal and zeros beyond it. Conversely take $y=e_0$, $x=(1,r_1,\ldots,r_{m-1})^{\mathsf T}$, let $A_1$ shift $e_i$ to $e_{i+1}$ and $e_{m-1}$ to zero, and put $A_0=yx^{\mathsf T}-A_1$. This gives the correct runs. It gives every word probability as well: summing out unspecified letters separates the required ones into runs with product probabilities, just as in the given process, and inclusion-exclusion recovers the word law.

If $[w]=0$, then $[1^i w 1^j]=0$ for all $0\le i,j<m$. The row vectors $x^{\mathsf T}A_1^i$ and the columns $A_1^j y$ each span by invertibility of the Hankel matrix. Hence the product for $w$ vanishes as a matrix. But $A_1$ has nullity one, and $A_0$ is invertible: $A_0v=0$ forces $x^{\mathsf T}v=0$ from the first coordinate and then $A_1v=0$, so $v=0$ since $r_{m-1}>0$. Nullity is subadditive under products; thus $w$ has length at least $m$. □

**Lemma 5.** Every binary two-block factor satisfies, for any $\eta>0$,

$$
r_2\le 1/27+4\eta+2r_3/\eta^2.
$$

*Proof.* Write $W(s,t)$ for the indicator of output one from two independent inputs of law $\nu$, and $a(s),b(s)$ for the incoming and outgoing masses at $s$. Then $r_3=\iint a(s)W(s,t)b(t)\,d\nu(s)d\nu(t)$. Delete all arrows entering $\{a<\eta\}$, leaving $\{b<\eta\}$, or satisfying $a(s),b(t)\ge\eta$. The removed mass is at most $2\eta+r_3/\eta^2$. Every remaining path of length two has its three successive vertices in the disjoint classes

$$
\{a<\eta,\ b\ge\eta\},\qquad
 \{a\ge\eta,\ b\ge\eta\},\qquad
 \{a\ge\eta,\ b<\eta\}.
$$

Its probability is at most the product of the three masses, hence at most $1/27$. A lost path must use a deleted arrow in one of two positions. □

*Proof of Theorem 3.* Use the special process $X$ of Aaronson, Gilat, Keane and de Valk [6] with $p=r_1=1/4$, $r_2=1/16$, $r_3=0$; see also [2, §4.2]. Here is a direct verification of existence. Use the three-dimensional shift construction in Lemma 4 with these run values. For a suffix $w$ consider the triple of formal probabilities $([w],[1w],[11w])$. If this triple is $c(1,a,b)$ with $c>0$, prefixing a symbol gives

$$
1:\ c(a,b,0),\qquad 0:\ c(1-a,1/4-b,1/16).
$$

The region $0\le a\le1/2$, $0\le b\le\min(a/2,1/8)$ is invariant after normalization, starting at $(1/4,1/16)$ for the empty suffix. Indeed for a one the normalized pair is $(b/a,0)$ when $a>0$ and otherwise the vector vanishes. For a zero the inequalities follow from $1-a\ge1/2$ and $1/4-b\ge1/8$. A zero vector stays zero. This proves nonnegativity and hence existence.

Independently take independent identically distributed labels $L_i$ in $\{0,\ldots,m-3\}$, giving each positive label a positive mass and their union mass $\epsilon$; use only zero for $m=3$. Put

$$
Y_i=\begin{cases}
 X_i & L_i=L_{i+1}=0,\\
 \mathbf1_{\{L_i<L_{i+1}\}}&\text{otherwise}.
 \end{cases}
$$

This process is stationary and one-dependent, since separated halves use independent halves of $X$ and disjoint label sets. A run of ones requires nondecreasing labels with at most three initial zeros and no repeated positive label. Thus $r_m(Y)=0$, and $r_{m-1}(Y)>0$ by using three zeros followed by all positive labels in order, with the first two bits of $X$ equal to one. Lemma 4 applies. As $\epsilon\to0$, the first three run probabilities tend to those of $X$. Since $1/16>1/27$, first choosing $\eta$ small and then $\epsilon$ small contradicts Lemma 5 for $Y$ if it were a two-block factor.

For the two-block examples use strict increases of successive independent uniform labels on an ordered alphabet of size $m$. Again $r_{m-1}>0=r_m$. Finally flip each output independently with probability $1/4$, using an extra independent bit at the left input position. All words now have positive probability. The two new letter matrices are $(3A_0+A_1)/4$ and $(A_0+3A_1)/4$, so the dimension is at most $m$. Conversely the change is invertible and preserves the sum: applying its inverse to any representation recovers all the old word probabilities by multilinearity. This proves the matching lower bound. □

**AI usage.** OpenAI Dot developed the arguments and drafted this note.

## References

1. V. de Valk. [One-dependent processes: two-block-factors and non-two-block-factors](https://ir.cwi.nl/pub/13206). CWI Tract 85, 1994. [Introduction, §12, p. 23](https://ir.cwi.nl/pub/13206/13206D.pdf#page=27); [Conjectures and open problems, p. 156](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160).

2. Y. Drori. [On a Class of One-Dependent Processes and Two-Block Factors of Markov Chains](https://www.researchgate.net/publication/305388128_On_a_Class_of_One-Dependent_Processes_and_Two-Block_Factors_of_Markov_Chains). M.Sc. thesis, Tel Aviv University, 2005, pp. 15–17, 36–38.

3. R. M. Burton, M. Goulet and R. Meester. [On 1-dependent processes and $k$-block factors](https://doi.org/10.1214/aop/1176989014). Ann. Probab. 21 (1993), 2157–2168.

4. A. E. Holroyd and T. M. Liggett. [Finitely dependent coloring](https://doi.org/10.1017/fmp.2016.7). Forum Math. Pi 4 (2016), e9.

5. H. Jaeger. [Observable operator models for discrete stochastic time series](https://doi.org/10.1162/089976600300015411). Neural Comput. 12 (2000), 1371–1398. See the [2012 addendum](https://www.ai.rug.nl/minds/uploads/addendumProbClock.pdf) on the probability clock.

6. J. Aaronson, D. Gilat, M. Keane and V. de Valk. [An algebraic construction of a class of one-dependent processes](https://www.jstor.org/stable/2244201). Ann. Probab. 17 (1989), 128–143.
