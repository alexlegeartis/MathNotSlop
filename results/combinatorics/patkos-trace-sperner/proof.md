# Original question

For $1\le k\le l\le n$, let $f(n,k,n-l)$ be the largest size of a family $\mathcal F\subseteq 2^{[n]}$ such that, for every $l$-set $D$, the trace $\{F\setminus D:F\in\mathcal F\}$ has no strict inclusion chain of $k+1$ sets. Write $B_n=\binom{n}{\lfloor n/2\rfloor}$.

> For any pair of integers $k\le l'$, the following holds: $$f(n,k,n-l')=\Theta_{k,l'}\!\left(
>  \frac{1}{n^{l'-k+1}}\binom n{\lfloor n/2\rfloor}\right).$$ *Patkós, Conjecture 4.1, p. 5 of the 2011 preprint (Patkós 2011); journal publication (Patkós 2012).*



**Theorem 1**. *For fixed $l\ge k\ge2$ and $d=\lfloor(l-k+2)/2\rfloor$, $$f(n,k,n-l)\ge (2n)^{-d}B_n$$ for all sufficiently large $n$. Thus Conjecture 4.1 is false for every $l>k\ge2$. For every fixed $l\ge2$, $$f(n,2,n-l)=\Theta_l\!\left(n^{-\lfloor l/2\rfloor}B_n\right).$$*



# 1. The ranks of deleted coordinates

Let $\mathcal F$ be uniform and suppose $|F\setminus G|\ge d+1$ for all distinct $F,G\in\mathcal F$. If deleting $D$ gives a strict chain $F_0\setminus D\subsetneq\cdots\subsetneq F_k\setminus D$, then $S_i=F_i\cap D$ have strictly decreasing sizes. Moreover $F_i\setminus F_{i+1}=S_i\setminus S_{i+1}$. Each of the $k-1$ interior sizes therefore belongs to $[d+1,l-d-1]$: the outgoing difference forces at least $d+1$ included coordinates, and the incoming difference forces at least $d+1$ excluded ones. This interval contains fewer than $k-1$ integers since $2d>l-k$. Thus $\mathcal F$ has the required trace property.

Use the finite-field construction of Graham and Sloane (Graham and Sloane 1980, Theorem 4): choose a prime $n<q<2n$, distinct $t_x\in\mathbb F_q$ for $x\in[n]$, and put $r=\lfloor n/2\rfloor$. Color each $r$-set $F$ by the coefficients of degrees $r-1$ through $r-d$ in $\prod_{x\in F}(X-t_x)$. Take $n$ large so $r\ge d$. If two sets of the same color have $s=|F\setminus G|\le d$, the difference of their monic polynomials has degree at most $r-d-1$. It is divisible by the common intersection factor of degree $r-s\ge r-d$, so the difference is zero and $F=G$. A largest color class has size at least $q^{-d}B_n$. This proves the lower bound. If $l>k$, then $d<l-k+1$. For $(k,l)=(2,3)$ one can simply use the $n$ classes of the sum of the elements modulo $n$ to get the counterexample.

# 2. A sharp upper bound for forbidding three-term traces

Now put $d=\lfloor l/2\rfloor$ and $h=\lfloor n/4\rfloor$. For any permutation of $[n]$, let $A,B$ be the first and last $h$ elements, and let $C_r$ be the prefix of length $r$. For $h\le r\le n-h$, form a bipartite graph $G_r$ between $\binom A d$ and $\binom B d$. Put an edge $(U,V)$ if $(C_r\setminus U)\cup V\in\mathcal F$. We use two constraints.

*Within a rank.* A three-edge simple path has edges $(U_0,V_0),(U_0,V_1),(U_1,V_1)$ in order after orienting it from the right. Delete $U_1\cup V_0$. The three corresponding traces increase strictly: the two additions are $V_1\setminus V_0$ and $U_0\setminus U_1$. If $l$ is odd, pad the deleted set by one point other than a witness from each addition. Consequently every nonisolated component is a star, and the edge count is bounded by the number of incident vertices.

*Across ranks.* If the same $U$ is incident at three ranks $r_1<r_2<r_3$, choose edges $(U,V_i)$ at those ranks. Delete $V_1\cup V_2$ and pad within $A\cup B$ to a total of $l$ deletions. The three traces are weakly increasing on $A\cup B$ and strictly increasing on its complement. If the same $V$ is incident at three ranks, delete $U_2\cup U_3$ and pad in the same way, with the same conclusion. These arguments apply for $n$ large enough that $2h\ge l$. Each vertex on either side is incident in at most two ranks.

It follows that each permutation satisfies $\sum_{r=h}^{n-h}|E(G_r)|\le4\binom hd$. For a uniform permutation, each fixed choice of $d$ positions in the first and last blocks produces a uniform $r$-set after the swap. Averaging the edge bound and dividing by $\binom hd^2$ gives $$\sum_{r=h}^{n-h}\frac{|\mathcal F\cap\binom{[n]}r|}{\binom nr}
       \le \frac{4}{\binom hd}.$$ Thus at these ranks there are $O_l(n^{-d}B_n)$ members. All other ranks together have at most $2^{n+1}e^{-n/8}$ subsets by the binomial tail bound. This proves the claimed order.

# Related work and scope

Patkós proved the fixed-$l$ order for $k=1$ earlier (Patkós 2009). His 2012 paper gives a uniform-layer upper bound on the diagonal $k=l$ and a weaker bound without uniformity. The exact theorem for one deletion in (Patkós 2013) concerns the different regime $k>l$. Gerbner, Patkós and Vizer study other forbidden trace posets in (Gerbner, Patkós, and Vizer 2018), including the butterfly and complete two-level posets. The counterexamples here use the classical constant-weight coloring; the rank restriction on deletion masks and the across-rank incidence bound provide the new arguments. We do not settle the $k=l\ge3$ cases or Conjecture 1.1.

# AI Usage

OpenAI Dot developed the deletion-mask obstruction and the swap test with a random prefix, checked the original formulation and related literature, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot research agent checked the original statement, the equal-rank and across-rank constraints, and the averaging proof.





Gerbner, Dániel, Balázs Patkós, and Máté Vizer. 2018. “Forbidden Subposet Problems for Traces of Set Families.” *Electronic Journal of Combinatorics* 25 (3): P3.49. <https://doi.org/10.37236/7073>.





Graham, Ronald L., and Neil J. A. Sloane. 1980. “Lower Bounds for Constant Weight Codes.” *IEEE Transactions on Information Theory* 26 (1): 37–43. <https://fanchunggraham.ucsd.edu/ron/papers/80_05_constant_weight.pdf>.





Patkós, Balázs. 2009. “L-Trace k-Sperner Families of Sets.” *Journal of Combinatorial Theory, Series A* 116 (5): 1047–55. <https://doi.org/10.1016/j.jcta.2009.02.003>.





———. 2011. “A Note on Traces of Set Families.” <https://arxiv.org/pdf/1111.4636v1#page=5>.





———. 2012. “A Note on Traces of Set Families.” *Moscow Journal of Combinatorics and Number Theory* 2 (1): 47–55. <https://www.renyi.hu/~patkos/trace_kl3.pdf>.





———. 2013. “Families That Remain k-Sperner Even After Omitting an Element of Their Ground Set.” *Electronic Journal of Combinatorics* 20 (1): P32. <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i1p32>.




