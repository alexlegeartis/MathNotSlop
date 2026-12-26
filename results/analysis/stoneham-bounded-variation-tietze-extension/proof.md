# A Tietze extension theorem for Ashton–Doust bounded variation

[Original BV extension question](https://web.maths.unsw.edu.au/~iand/PG-Conf/abstract-book-2021.pdf#page=43), Stoneham 2021. Real norm-preserving extension and complex variation factor √2; no AC limit claim.

For a finite planar set \(F=\{z_1,\ldots,z_m\}\), let \(\mathcal C\) consist of all its strict affine cuts (half-planes with boundary avoiding \(F\)), and put
\[
d_C(i,j)=|\mathbf 1_C(z_i)-\mathbf 1_C(z_j)|,\qquad d_{ij}=|f(z_i)-f(z_j)|.
\]
Write \(V\) for the Ashton--Doust variation. The finite formula we need is
\[
V(f;F)=\min_{\lambda_C\ge0}\left\{\sum_C\lambda_C:
             \sum_C\lambda_Cd_C(i,j)\ge d_{ij}\quad(i<j)\right\}.
\]
It is feasible, and every feasible objective bounds the variation from above, because the variation of a strict half-plane indicator on \(F\) is at most one.

Here is a short proof of the opposite inequality. For integer multiplicities \(n_{ij}\ge0\), not all zero, repeat each of the \(N=\sum n_{ij}\) pairs in an alternating block of \(2M\) steps, then join the blocks. If \(k=\max_C\sum n_{ij}d_C(i,j)\), the resulting list has curve variation at least \(2M\sum n_{ij}d_{ij}\). For any line, count its path-preimage components on the blocks. A pair with opposite, exactly one on-line, both on-line, or strictly same-side endpoints contributes at most \(2M,M+1,1,0\), respectively. Two small opposite parallel offsets avoiding \(F\) have average strict-separation indicators \(1,1/2,0,0\) in these cases. Hence the block components total at most \(2Mk+N\), and the bridge segments add at most \(N\). The variation factor is therefore at most \(2Mk+2N\). Sending \(M\to\infty\), clearing denominators and passing to a limit gives
\[
\sum_{i<j} w_{ij}d_{ij}\le V(f;F)\max_C\sum_{i<j} w_{ij}d_C(i,j)
\quad(w_{ij}\ge0).
\]
Finite LP duality proves the formula. For a singleton the formula is trivially zero.

Now let \(\sigma\subset\tau\) be nonempty compact planar sets and \(f\in BV(\sigma)\). Fix a finite nonempty \(F\subset\sigma\), let \(M=\|f\|_\infty\), and choose optimal cut weights for \(f|_F\). Realize each cut by a half-plane on \(\tau\), or by a continuous piecewise-linear ridge ramp \(r_C\) taking the exact cut-indicator values on \(F\). The ramp has variation at most one. Set
\[
D(z,w)=\sum_C\lambda_C|r_C(z)-r_C(w)|.
\]
This is a pseudometric on \(\tau\), with \(D(a,b)\ge|f(a)-f(b)|\) on \(F\), and \(\sum_C\lambda_C=V(f|_F;F)\le V(f;\sigma)\).

For real \(f\) the function
\[
h_F(z)=\min_{a\in F}\big(f(a)+D(z,a)\big)
\]
is 1-Lipschitz in \(D\) and agrees with \(f\) on \(F\). Clamp its values to \([-M,M]\); this preserves both properties. On every list its curve variation is bounded by the sum of the weighted ramp variations, so \(V(h_F;\tau)\le V(f;\sigma)\). For complex \(f\), apply the same construction to its two real coordinates using the same \(D\). Their combined map is \(\sqrt2\)-Lipschitz in \(D\). Project onto the closed complex disk of radius \(M\), a nonexpansive map fixing the values on \(F\). This gives \(V(h_F;\tau)\le\sqrt2 V(f;\sigma)\), and in both cases \(\|h_F\|_\infty\le M\).

Finally consider the compact product \([-M,M]^\tau\), or the product of closed disks of radius \(M\) for complex values. Impose all closed exact data constraints \(g(a)=f(a)\) for \(a\in\sigma\), and all closed finite-list inequalities
\[
\operatorname{cvar}(g,S)\le c\,V(f;\sigma)\operatorname{vf}(S)
\quad(S\subset \tau),
\]
where \(c=1\) for real and \(\sqrt2\) for complex values. Every finite subfamily has a common satisfying function by the preceding finite interpolation (which satisfies all variation constraints). By compactness the entire family has a common solution \(g\). It extends \(f\), has \(\|g\|_\infty=M\) since it agrees on \(\sigma\), and has the claimed variation bound. For real \(f\) restriction monotonicity gives equality of the BV norms. The argument works even for arbitrary planar sets if variation is defined by the same finite-list supremum.

The classical McShane extension, finite LP duality, and product compactness are credited. Independent OpenAI Dot review checked the proof.
