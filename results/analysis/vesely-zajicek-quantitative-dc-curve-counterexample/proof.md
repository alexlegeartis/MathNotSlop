## Definitions
For a partition 0=t_0<...<t_n=1, put h_i=t_{i+1}−t_i, v_i=(φ(t_{i+1})−φ(t_i))/h_i, i=0,...,n−1. Bounded convexity K_0^1 φ is the supremum of V=∑_{i=1}^{n−1}||v_i−v_{i−1}|| over all partitions (2008 Definition2.1). The DC definition is existence of a continuous convex scalar control g such that g+y*∘F is convex for each unit y* in Y*. In particular Hahn–Banach yields midpoint inequality
\[
 \left\|\frac{F(x)+F(y)}2-F\left(\frac{x+y}2\right)\right\|
 \le\frac{g(x)+g(y)}2-g\left(\frac{x+y}2\right).
\]
This necessity suffices for the counterexample.

## Uniform polygonal energy estimate
Let x_0,...,x_n be points in a set of diameter D, and v_i=(x_{i+1}−x_i)/h_i for any positive h_i summing to one. Write L=max||v_i|| and V=sum adjacent velocity differences. Then
\[
 \sum_{i=0}^{n-1}h_i\|v_i\|^2\le9D V+\frac92DL. \tag{E}
\]
Proof: split consecutive velocity indices greedily into blocks. At a first unused index a with speed s=||v_a||>0, let b>a be the first index at which the variation sum ∑_{j=a+1}^b||v_j−v_{j−1}||≥s/2, or b=n if none. The block contains a,...,b−1. By construction each velocity in the block has distance <s/2 from v_a (including a itself); hence norm ≤3s/2. A norm-one functional g with g(v_a)=s has g(v_j)≥s/2 throughout. Writing T=∑_{j=a}^{b−1}h_j, we get
\[
 D\ge g(x_b-x_a)=\sum_{j=a}^{b−1} h_j g(v_j)\ge sT/2,
\]
hence block energy ≤(9s²/4)T≤(9/2)Ds. For a nonfinal block b<n this is ≤9D times its variation including the exit jump (from a to b). Those charged variation sums are disjoint between successive blocks. For the final block b=n energy≤(9/2)DL. When s=0 skip that single zero-speed interval, charging zero energy; uncharged variation can only increase V. This proves (E), including n=1 and zero speeds. No differentiability or geometrical special property of X needed.

## Every C^{1,1} map on a bounded open convex set obeys the requested estimate
Let A have diameter D<∞, F:A→Y continuously Fréchet differentiable, with Lip DF≤M and sup||DF||≤H<∞. Then F is H-Lipschitz by the segment integral. For an arbitrary partition of an arbitrary Lipschitz φ:[0,1]→A, put x_i=φ(t_i), v_i as above, and w_i=(F(x_{i+1})−F(x_i))/h_i. Expansion of the two consecutive secants at the common x_i using differentiability and Lipschitz DF on their segments gives
\[
 \|w_i-w_{i-1}\|\le H\|v_i-v_{i-1}\|
 +\frac M2\big(h_i\|v_i\|^2+h_{i-1}\|v_{i-1}\|^2\big).
\]
Indeed the Taylor remainder after division by h_i has norm ≤ M h_i||v_i||²/2, and the backwards secant is analogous. Sum, then use (E) with L≤Lipφ, V≤Kφ. Taking the supremum over all partitions shows
\[
 K_0^1(F\circ\varphi)\le (H+9MD)K_0^1\varphi+\frac92MD\operatorname{Lip}\varphi. \tag{*}
\]
If Kφ=∞ the inequality is automatic for positive coefficient; constant F trivial. On bounded A a Lipschitz DF automatically gives bounded DF, so all C^{1,1} maps satisfy the exact demanded inequality with constants independent of the curve. This is stronger than qualitative bounded-convexity preservation.

## Explicit reflexive quadratic counterexample
Take X=ℓ⁴ real, Y=ℓ² real, A={||x||_4<1}, F(x)=(x_j²)_j. Pointwise coordinate multiplication bilinear is bounded ℓ⁴×ℓ⁴→ℓ² by Hölder. Thus F is a continuous quadratic polynomial on all X, DF(x)h=(2x_jh_j), ||DF(x)||≤2||x||_4, Lip DF≤2. On A use H=M=2, D=2; (*) yields α=38,β=18. Both X,Y are separable reflexive. More generally F:ℓ^p→ℓ^{p/2} for any p>2 has the same bounds on the open unit ball.

Suppose F has a continuous convex control g on a neighborhood of 0. By continuity, choose r>0 so that the ball of radius r is in its domain and g is bounded above there by B. Fix N and a=r/(2 N^{1/4}). Set x_k=a∑_{j=1}^k σ_j e_j for independent uniform signs σ_j∈{−1,1}, k=0,...,N. Each point has ℓ⁴ norm≤r/2. The midpoint identity for this quadratic map is
\[
 \tfrac12(F(x+a e_k)+F(x-a e_k))-F(x)=a^2 e_k.
\]
Thus conditionally on earlier signs, the mean of g(x_k) is at least g(x_{k−1})+a². Iterating gives E g(x_N)≥g(0)+Na²=g(0)+(r²/4)√N, contradicting boundedness B. Hence F is not DC in any neighborhood of zero. Since F(x+h)=F(x)+2x⊙h+F(h), removing affine terms and translating shows F is nowhere locally DC. For p>2 the growth is N^{1−2/p}. This is a self-contained witness.

## Scalar companion (same question, no new count)
Kalton–Konyagin–Veselý, Delta-semidefinite and delta-convex quadratic forms in Banach spaces, Positivity 12 (2008), 221–240, DOI10.1007/s11117-007-2106-6, https://kaltonmemorial.missouri.edu/assets/docs/pos2008a.pdf#page=16, prove a continuous quadratic form q:ℓ¹→R not DC and by Proposition 2.15 not DC on any neighborhood of zero (indeed on any open convex set). Any continuous quadratic form is C^{1,1}, with bounded derivative on the unit ball (their Fact1.1). Applying (*) gives a scalar counterexample to the same quantitative Problem7, with their full old quadratic construction credited. Their published Example 3.6 concerns the different qualitative Problem 6 only. The same published Example 3.6 explicitly confirms that Zelený's 2002 C^{1,1} example on scalar ℓ^p for p>2 is DC on no neighborhood of zero. Restriction to a bounded ball and (*) therefore also give a scalar reflexive counterexample; the main vector witness is self-contained.


## Source and prior
The quantitative question is Problem 7 of Veselý and Zajíček (1989), reproduced in their later joint work with Duda (2003), author preprint p. 6, Eq. (1.1), and in [Veselý–Zajíček (2008), p. 333, Eq. (11)](https://emis.de/ft/45748#page=13). The original monograph was not directly accessed; these author restatements establish the precise scope. Qualitative Problem 6 and non-DC C¹,¹ and quadratic examples are prior, e.g. Duda–Veselý–Zajíček (2003), Zelený (2002), and Kalton–Konyagin–Veselý (2008). The published last work's Example 3.6 and Proposition 2.15 give the scalar companion, with its authors credited. The new ingredient is the uniform quantitative curve energy estimate on bounded domains.

## AI Usage
OpenAI Dot identified the source question, developed the polygonal energy estimate and explicit reflexive square-map proof, researched prior work and drafted the note.

## AI Reviewers
A separate OpenAI Dot root agent independently checked the original-author 2008 question, the polygonal block estimate, Taylor estimate and midpoint-control contradiction. No formal check claimed.
