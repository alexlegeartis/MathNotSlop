#### The question.

For a subset $T$ of the coordinatewise ordered square grid, let $M(T)$ count maximal chains of the entire grid contained in $T$. Johnson, Leader and Russell asked for the maximum of $M(T)$ at a fixed size (Johnson, Leader, and Russell 2015, Question 9). Kittipassorn’s proposed answer, printed in Luo’s report (Luo 2021, Conjecture 2.6, p. 37) and attributed there to a 2014 unpublished manuscript, fills the columns $C_d=\{(x,y):y-x=d\}$ in order $C_0,C_1,C_{-1},C_2,C_{-2},\ldots$, filling each from bottom to top. The conjecture asserts optimality of this greedy prefix at every size.



**Theorem 1**. *Use coordinates $\{0,\ldots,L\}^2$, and write $$B_w=\{(x,y):|y-x|\leq w\},\qquad
 p_a=(a,a+w+1),\quad 0\leq a\leq m=L-w-1.$$ For $w\geq3$, among the sets obtained by adding a consecutive $r$-point segment of $C_{w+1}$ to $B_w$, the maximizing segment starts closest to $(m-r+1)/2$. These are the only maximizing starts. In particular, if $1\leq r\leq m-1$, the segment $p_1,\ldots,p_r$ strictly improves the conjectured segment $p_0,\ldots,p_{r-1}$.*





*Proof.* A maximal chain is a monotone unit-step path between the two opposite corners. Its difference coordinate $y-x$ makes nearest-neighbor steps. Let $A$ be the adjacency matrix of the path on $-w,\ldots,w$ and put $$u_j=(A^{w+2j})_{0,w},\qquad v_j=(A^{2j})_{w,w}\qquad(j\geq0).$$ If a chain has the exact list of exterior visits $p_{a_1},\ldots,p_{a_s}$, with increasing indices, its number of realizations is $$\label{vis}
 u_{a_1}u_{m-a_s}\prod_{i=1}^{s-1}v_{a_{i+1}-a_i-1}.$$ Indeed, the only possible predecessor and successor at $p_a$ have difference $w$. The prefix has $w+2a_1$ steps, the reversed suffix has $w+2(m-a_s)$, and each internal piece between the forced inward steps has $2(a_{i+1}-a_i-1)$. Both original coordinates increase, so their specified endpoints make all intermediate grid constraints automatic.

The positive sequence $u$ is strictly log-concave. Fold $A$ by reflection onto the orthonormal basis $e_0,(e_{-i}+e_i)/\sqrt2$, $1\leq i\leq w$, obtaining a tridiagonal matrix $H$ with off-diagonal entries $\sqrt2,1,\ldots,1$ and zero diagonal. The endpoint cofactor of $I-zH$ has numerator $\sqrt2 z^w$; unfolding divides by $\sqrt2$. The eigenvalues of $H$ are simple by the three-term eigenvector recurrence, and nonzero eigenvalues occur in pairs $\pm\lambda_i$. Hence $$\sum_{j\geq0}u_j t^j=
  \prod_{i=1}^{\lfloor(w+1)/2\rfloor}(1-\lambda_i^2 t)^{-1}.$$ Here there are at least two geometric factors. To check strict log-concavity directly, if $a_j>0$ is log-concave and $c_j=\sum_{i=0}^j s^i a_{j-i}$, $s>0$, then for $j\geq1$ $$c_j^2-c_{j-1}c_{j+1}
 =a_j s^j+\sum_{i=0}^{j-1}s^i
 (a_ja_{j-i}-a_{j+1}a_{j-1-i})>0.$$ Every summand in parentheses is nonnegative by decreasing successive ratios. Iteration proves the claim.

For a segment starting at $b$, group <a href="#vis" data-reference-type="eqref" data-reference="vis">[vis]</a> by the span $h=a_s-a_1$ of the visit list. The excess over $M(B_w)$ becomes $$\sum_{h=0}^{r-1} W_h\sum_{j=b}^{b+r-1-h}u_j u_{m-h-j}.$$ Here $W_h\geq0$ is the sum of the products of the $v$’s over relative visit lists with endpoints $0,h$, and $W_0=1$. For fixed $h$, the sequence $q_h(j)=u_j u_{m-h-j}$ is symmetric about $(m-h)/2$ and strictly decreases with distance from that center, by strict log-concavity. Increasing $b$ by one changes the inner sum by $q_h(b+r-h)-q_h(b)$. Its sign is the sign of $m-r-2b$, by comparing squared distances to the center. That sign is independent of $h$, and $W_0=1$ makes the gain strict whenever the sign is positive. This proves both assertions. ◻



#### A small witness.

Take $L=6,w=3,r=1$. The band has $37$ points. The symmetric two-step counts on $\{-3,-1,1,3\}$, in endpoint and inner coordinates, evolve by $(a,b)\mapsto(a+b,a+3b)$. Thus $u_0=1,u_1=4,u_2=14$. The greedy addition $(0,4)$ gives $14$ new chains, whereas $(1,5)$ gives $16$. The $12$-step band return count is $792$, obtained by iterating the corresponding even-site two-step matrix, so the total counts are $806$ and $808$. More generally the theorem gives a strict counterexample on every grid of side length at least seven.

#### Scope and prior work.

Kittipassorn’s fixed-layer-cardinality compression, reproduced in Luo’s Lemma 2.5 and Appendix A, is compatible with this counterexample. So are Luo’s initial exact range and his general one-Lipschitz-profile reduction. The theorem refutes the claimed greedy optimum and optimizes the position of a consecutive partial column over a fixed band. It does not determine the global maximum asked by Johnson, Leader and Russell.

#### AI Usage.

OpenAI Dot developed the exterior-visit decomposition and the endpoint-walk argument, checked the small integer counts, and drafted the note.

#### AI Reviewers.

A separate OpenAI Dot review checked the primary conjecture, the exact exterior-visit count, the resolvent cofactor, strict log-concavity, and the numerical witness.





Johnson, J. Robert, Imre Leader, and Paul A. Russell. 2015. “Set Systems Containing Many Maximal Chains.” *Combinatorics, Probability and Computing* 24 (3): 480–85. <https://arxiv.org/abs/1309.4643>.





Luo, On Ki. 2021. “The Johnson–Leader–Russell Question on Square Posets.” *Hang Lung Mathematics Awards* 9: 33–49. <https://hlma.hanglung.com/getattachment/a0abb8c2-4b3b-4c05-b47c-cebc5b532172/11-silver.pdf>.




