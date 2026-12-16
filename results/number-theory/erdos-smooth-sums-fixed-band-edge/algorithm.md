# Representation algorithm for a prescribed band

Companion to Appendix A of the manuscript. Fix pairwise coprime integer bases $A,B,C>1$ and a rational width ratio $\lambda>1$. All comparisons are exact. The proof is asymptotic; the algorithm needs neither the optimal interval nor a practical threshold.

1. Precompute $D=\prod_{p\mid A}p^{v_p(B^\ell-1)}$, where $\ell$ is chosen as in Lemma 3, and choose the fixed integer $E$ from Matveev's exponent.
2. At rational scale $v$, enumerate $\mathcal W_v$. Compute $J=\max(1,\lfloor\log_2 v\rfloor)$ by comparing with powers of two, and take the largest $r\ge0$ with $A^{Er}\le J$. Put $Q=A^r$. The local fallback is exact subset-sum dynamic programming, returning the widest centered interval it certifies, or an empty marker.
3. If $r=0$, $D\nmid Q$, or the band does not contain a reserve as in Lemma 3, fall back. The reserve uses terms of the form $B^jC^k$: one representative of each residue mod $Q$ congruent to $1\bmod D$ and at least $D$ distinct representatives of $1\bmod Q$. Record a shift using at most $D$ distinct reserved terms for each residue mod $Q$.
4. Recurse once to $v/Q$. If the child interval is empty, fall back. For a child interval $[L,U]$, put $P=Q(U-L)$. Let $R$ be the sum of the reserve and $H$ the largest shift. Fall back if $H>P$ (initial interval empty) or $R>P+1$ (gap).
5. Join $[QL+H,QU]$ to $[QL+R,QU+R-H]$ and adjoin each unused weight $w$. Fall back if $w$ exceeds the current interval's number of integers, or if the final width squared is less than $v^2J$. Otherwise return the centered interval and the reconstruction data.
6. To reconstruct, process the appended weights backwards. If the current target exceeds the preceding upper endpoint, include that weight and subtract it. If the remaining target lies only in the reflected partial interval, reflect it first. Subtract the recorded residue shift, divide by $Q$, and make one child call. Scale the child subset by $Q$, add the shift's terms, and undo any reflection by complementation in the partial band. Add back the chosen appended weights.

This does not decide membership outside the returned interval. For fixed parameters, fallback occurs only at bounded scales. A subset for any target in the returned interval is reconstructed in a number of bit operations polynomial in the bit length of $t$.
