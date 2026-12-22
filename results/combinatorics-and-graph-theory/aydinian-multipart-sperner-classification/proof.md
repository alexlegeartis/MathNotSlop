# Original question

Partition the ground set into $M$ blocks $X_i$ of size $2^\ell-1$. A family is $M$-part Sperner if it contains no comparable distinct members whose difference lies in a single block; it is homogeneous if membership depends only on the tuple of block-intersection sizes. In (Aydinian et al. 2011, Conjecture 7.1(ii), p. 720), the authors propose that every homogeneous maximizer in this setting is of the form in their Eq. (31):

> If $\mathcal F$ is a homogeneous $M$-part Sperner family and $\mathcal F\notin\mathcal F_0^{(M)}$, then $\mathcal F$ is not of maximum size. *Conjecture 7.1(ii), p. 720, (Aydinian et al. 2011).*

In rank-tuple notation their proposed support is $$\mathcal S_0 =
  \left\{ (\pi_1(j_1),\ldots,\pi_M(j_M)):
      \ j_i\in\{0,\ldots,2^\ell-1\},\
      j_1\mathbin{\oplus}\cdots\mathbin{\oplus}j_M=0 \right\},
  \tag{31}$$ where $\oplus$ is bitwise XOR and each $\pi_i$ lists the local ranks in nonincreasing order of their binomial weights. The allowed permutations are independent across the blocks. Here we consider only $\ell=2$; the exact optimal size in this case was already established in (Aydinian et al. 2011, Theorem 7.3).



**Theorem 1**. *Let $M\ge1$ and let every block have size three. In each block label the two ranks of weight $3$ by $(0,0),(0,1)$, and the two ranks of weight $1$ by $(1,0),(1,1)$. Write $(h,b)$ for the resulting binary vectors and work over $\mathbb F_2$. Set $H=\{h\in\mathbb F_2^M:\sum_i h_i=0\}$. The homogeneous maximizers are precisely the supports $$h\in H,\qquad \sum_i b_i=\phi(h),
       \qquad \phi:H\longrightarrow\mathbb F_2
       \text{ arbitrary}.$$ The optimum size is $4^{M-1}(2^M+1)$. The supports in (31) are precisely those for which $\phi$ is affine on $H$.*





*Proof.* A homogeneous support meets each coordinate line at most once. Indeed, two distinct occupied profiles on one line give comparable representatives, choosing the same subsets in all other blocks and nested subsets in the varying block. Conversely any forbidden pair would occupy two distinct profiles on a common line.

Let $s_M=4^{M-1}(2^M+1)$. At $M=1$ the optimum is $3$, and the theorem describes the choice of either rank of weight $3$. For $M\ge2$, consider the four slices obtained by fixing the last coordinate, and write $u_0,u_1,v_0,v_1$ for their weights in the first $M-1$ blocks, with $u_0,u_1$ corresponding to the heavy ranks. These supports are disjoint, since otherwise a last-coordinate line would be hit twice. Each is a legal support in $M-1$ blocks. Consequently the weighted size satisfies $$3u_0+3u_1+v_0+v_1
  \le 4s_{M-1}+8^{M-1}=s_M,$$ because it is twice $u_0+u_1$ plus the sum of all four slice weights. Each support of the stated form hits every line exactly once: the other coordinates force the missing $h_i$ and then the missing $b_i$. Its weight is $$2^{M-1}\sum_{h\in H}\prod_{i=1}^M 3^{1-h_i}
  =2^{M-1}\frac{4^M+2^M}{2}=s_M.$$

For equality, both heavy slices must have weight $s_{M-1}$, and the four slices must together cover the entire preceding profile cube: all profiles have positive weight. By induction the two heavy slices are supported on the even preceding $h$ vectors, and for each such vector each fills half of the preceding $b$ cube. Disjointness makes them fill that cube together, so both light slices are supported on the odd preceding $h$ vectors. Thus the full support has even $h$ parity. Full coverage of the last-coordinate lines gives exactly $4^{M-1}$ profiles, so every line in every direction is hit once. At fixed even $h$, this means that the indicator of the occupied $b$ vectors toggles across each edge of the binary cube. Its value at one vertex forces a single parity class throughout, giving the asserted function $\phi$.

Finally each sorting permutation in (31) respects the weight groups: it can only swap the two bits within either group. In coordinate $i$ this replaces $b_i$ by $b_i+f_i(h_i)$ with arbitrary $f_i:\mathbb F_2\to\mathbb F_2$. The XOR condition thus says that $h\in H$ and $\sum_i b_i=\sum_i f_i(h_i)$, which is an affine function on $H$. Conversely every affine function on $H$ extends affinely to $\mathbb F_2^M$ and is a sum of such one-coordinate functions. This proves the claimed exact scope of (31). ◻



For $M=3$, take $\phi(h)=h_1h_2$. Its values on the four vectors in $H$ have odd sum, whereas any affine function on this plane has even sum. This is a homogeneous maximizer of size $144$ not of form (31). The same function works for every $M\ge3$ by restriction to the even plane on the first three coordinates. The classification has $2^{2^{M-1}}$ supports, of which $2^M$ are affine. This refutes the universal assertion in part (ii), without addressing other parts of Conjecture 7.1, larger $\ell$, or nonhomogeneous equality.

# Related Work

The numerical bound above is not new; we use the authors’ slicing argument and track its equality cases. The related mixed orthogonal array formulation (Aydinian, Czabarka, and Székely 2012) does not give the equality classification proved here. A targeted search did not identify an earlier answer to this exact equality assertion.

# AI Usage

OpenAI Dot developed the equality argument by tracking the heavy and light slices in the published recurrence, then identified the nonaffine Boolean fiber giving the three-block counterexample.

# AI Reviewers

An independent OpenAI reviewer checked the all-$M$ classification, the allowed sorting permutations in Eq. (31), and the exact $144$-element counterexample.





Aydinian, Harout, Éva Czabarka, Péter L. Erdős, and László A. Székely. 2011. “A Tour of $M$-Part $L$-Sperner Families.” *Journal of Combinatorial Theory, Series A* 118 (2): 702–25. <https://doi.org/10.1016/j.jcta.2010.09.006>.





Aydinian, Harout, Éva Czabarka, and László A. Székely. 2012. “Mixed Orthogonal Arrays, $k$-Dimensional $M$-Part Sperner Multi-Families, and Full Multi-Transversals.” <https://arxiv.org/abs/1207.2646>.




