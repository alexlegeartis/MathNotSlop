# The question and occupation formulation

Pruss (Pruss 1997, printed p. 87, Open Problem 2) considers a walk on the positive integers starting at $1$, moving right with probability $p$ and left with probability $q=1-p$, with reflection of the left step at $1$ into a holding step. At each visit, beginning at time zero, it survives independently with probability $s_i$ at site $i$. On failure it dies at that site $r_L$. Write $s^*$ for decreasing rearrangement, equivalently $s^*_j=\sup_{|I|=j}\min_{i\in I}s_i$ for an arbitrary infinite sequence. The question is whether $$\mathbb E\Phi(r_L)\le \mathbb E\Phi(r_{L^*})$$ for all real $\Phi$ satisfying $\Phi(i)\le q\Phi(i-1)+p\Phi(i+1)$ with $\Phi(0)=\Phi(1)$, whenever the death-location payoffs are defined. We prove this using a stronger occupation count comparison. If $s^*\equiv1$ and there is no death, the natural extended maximum payoff $\sup_i\Phi(i)$ supplies the upper bound; this does not assign a finite death location to an immortal walk.



**Theorem 1**. *Let $U_j$ denote the expected number of successful departures from site $j$ before killing. For every site $j$, $U_j(s)\le U_j(s^*)$ (allowing infinite values). Consequently the asserted subharmonic payoff inequality holds.*



# Finite profiles

Begin with $0<p<1$, positive survival probabilities at $1,\ldots,N$, and zero survival thereafter. Put $h_i=1/s_i$ and $c=\sqrt{pq}$. The flow equations for successful departures are $$h_iU_i-pU_{i-1}-qU_{i+1}=\delta_{i1}$$ with the first diagonal changed from $h_1$ to $h_1-q$ and the terminal boundary $U_{N+1}=0$. Their coefficient matrix is diagonally similar to a symmetric tridiagonal matrix $M$ with off-diagonal $-c$ and these diagonals. It is positive definite: the finite killed-chain transition has spectral radius less than one (a run of right moves forces exit), and the matrix is a positive diagonal conjugate of the corresponding nonsingular symmetric killed-chain form. Equivalently its leading principal inverses and determinants are positive by the same finite absorption argument. Cramer’s rule gives $$\label{eq:cramer}
 U_j=p^{j-1}\frac{D_{j+1:N}}{D_{1:N}},\qquad D_{1:N}=\det M,$$ where the tail determinant has the ordinary diagonals $h_{j+1},\ldots,h_N$ and $-c$ off-diagonal. The empty tail determinant is one.

First fix $j$ and sort the suffix $j+1,\ldots,N$ in increasing order of $h$. We claim this does not decrease $U_j$. Define right loads $$r_{N+1}=0,\qquad r_i=c^2/(h_i-r_{i+1}).$$ They lie in $[0,\min(p,q)]$ by induction, since $h_i\ge1$ and $c^2/(1-\min(p,q))=\min(p,q)$. Eliminating the tail replaces the final diagonal of the prefix matrix by $h_j-r_{j+1}$ (with the original first-diagonal modification if $j=1$). The entry <a href="#eq:cramer" data-reference-type="eqref" data-reference="eq:cramer">[eq:cramer]</a> is increasing in this load, as the determinant of that prefix is affine increasing in the last diagonal and its inverse entry is the fixed positive numerator over that determinant. For adjacent suffix entries $a\ge b$, with load $r$ after them, direct subtraction gives $$(a-c^2/(b-r))-(b-c^2/(a-r))
 =(a-b)\left(1-\frac{c^2}{(a-r)(b-r)}\right)\ge0.$$ Indeed $a,b\ge1$, $r\le\min(p,q)$ imply $(a-r)(b-r)\ge c^2$. Thus swapping $a,b$ to $b,a$ increases the two-step load, and earlier recursions are increasing in their loads.

We now use exactly the minimum-insertion determinant comparison established in Pruss (Pruss 1997, printed p. 94, Lemma 3, Eqs. (17)–(19)). In the survival variables this comparison inserts a maximum of the remaining suffix at the next prefix slot, shifting intermediate entries, provided the preceding prefix has already been selected in decreasing order. By his Theorem 5 (printed p. 91, Eq. (10)), the survival determinant differs from $D_{1:N}$ by the permutation-invariant positive factor $\prod_i s_i$, so the comparison states that $D_{1:N}$ cannot increase. In the inverse variables $h_i$ this is minimum insertion.

Select-sort the prefix slots $1,\ldots,j$, maintaining the sorted tail after each step. If the next minimum lies within the prefix, insertion does not affect the numerator of <a href="#eq:cramer" data-reference-type="eqref" data-reference="eq:cramer">[eq:cramer]</a>. If it is in the sorted tail, choose its first slot $j+1$; the insertion replaces this tail entry by the former $h_j$, which is at least as large. The tail determinant cannot decrease, because its cofactor for a diagonal entry is positive. Apply the suffix-sorting result again. Each step has increased or preserved $U_j$ and after $j$ steps the full profile is sorted. This proves the comparison independently for every $j$.

Zero probabilities follow by positive approximation in the finite chain, with uniform geometric absorption from rightward runs. For $p=1$, the walk visits sites in order, so the successful count at $j$ is the product of the first $j$ survival probabilities, maximized by decreasing rearrangement. For $p=0$ it stays at $1$, whose survival probability is maximized by rearrangement; where immortal the natural payoff is $\Phi(1)$.

# Infinite profiles and terminal expectations

For $p>0$ the subharmonicity condition is $p[\Phi(i+1)-\Phi(i)]\ge q[\Phi(i)-\Phi(i-1)]$, and the boundary gives nonnegative increments by induction. Subtract $\Phi(1)$ so that $\Phi\ge0$. For a finite cutoff, telescoping the expected payoff along the successful steps yields $$\mathbb E\Phi(r_{L_N})=\sum_{i\ge1}U_i^{(N)}(P\Phi-\Phi)(i),$$ where $L_N$ stops the walk at its original death or at first arrival at site $N+1$, and the sum is finite. This holds since unsuccessful visits produce no additional movement; finite absorption has finite expectation. Every summand is nonnegative. For increasing $N$ the original successful counts increase to $U_i$, by monotone convergence of path counts. The decreasing rearrangements of the finite profiles increase coordinatewise to $s^*$. Coupling survival tests with common independent uniforms therefore proves the infinite occupation dominance from the finite result.

If $s^*$ is not identically one, there are infinitely many sites with hazard at least some $\delta>0$ in each profile. For $p>0$ the underlying reflected walk hits every finite level almost surely; conditional on the walk, the independent first-arrival tests at these sites guarantee eventual death. Thus $r_{L_N}\to r_L$ almost surely for both profiles. Fatou gives $$\mathbb E\Phi(r_L)\le\sum_i U_i(s)(P\Phi-\Phi)(i)
 \le\sum_i U_i(s^*)(P\Phi-\Phi)(i).$$ We must justify equality of the last sum with the sorted terminal payoff rather than assume finite expected killing time. If that payoff is infinite, the desired inequality is immediate. Otherwise $s^*_{N+1}\le1-\delta$ for large $N$. On paths reaching $N+1$ before or at killing, the cutoff payoff is $\Phi(N+1)$; conditional on reaching it alive, immediate death has probability at least $\delta$. Thus $$\Phi(N+1)\mathbb P(H_{N+1}\le L^*)
 \le\delta^{-1}\mathbb E[\Phi(r_{L^*})\mathbf{1}_{r_{L^*}=N+1}]\longrightarrow0 .$$ On all other paths the cutoff and original payoffs agree, with the indicators of death before the cutoff increasing to one. Consequently the cutoff expectations converge to the sorted terminal expectation. Monotone convergence of the nonnegative occupation sum supplies the required equality. This completes Open Problem 2.

# Priority and scope

The determinant insertion comparison and the survival determinant identity are the original Theorem 5 and Lemma 3 of (Pruss 1997). The new part is the monotonicity of tail loads, comparison of each occupation coordinate, and the cutoff passage for subharmonic terminal payoffs. This is separate from Pruss’s Open Problem 1. No prior exact OP2 resolution was found in targeted literature and Left to Solve searches. We neither assume finite mean killing time nor assert a literal terminal position on immortal paths.

# AI Usage

An OpenAI research agent selected the original question and developed the occupation comparison and cutoff proof. OpenAI Dot prepared the note.

# AI Reviewers

A separate coordinating OpenAI Dot pass checked the mathematics, and an additional independent AI reviewer verified the primary source, the original determinant identities and insertion hypotheses, finite matrix comparison and infinite cutoff argument. No human or Lean verification claimed.





Pruss, Alexander R. 1997. “One-Dimensional Random Walks, Decreasing Rearrangements and Discrete Steiner Symmetrization.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 33 (1): 83–112. <https://www.numdam.org/item/AIHPB_1997__33_1_83_0/>.




