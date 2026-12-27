# Exact verification

Original key: zwiers-von-storch-1995-appendix-ar1-effective-df-variance-monotonicity
Attempt: probability-2026-12-25-part23:12
Independent review: root mathematical, source, and independent exact-arithmetic review passed, 25 December 2026.
Priority: complete live official LTS 88,933 solved rows (exact zero); actual main b06efd263d22840746224fdaf13dc124cda39472 713,025 characters, exact title/source/semantic search zero. Targeted modern exact searches identified original and related references but no direct later closure. No firstness assertion.

The variance derivative reduces to the sign of \(H=(A'S-AS')/(1-r)^2\), where \(A=(n^2-S)(n^2T-2nU+S^2)\), \(S=\mathbf1^\top\Sigma\mathbf1\), \(T=\operatorname{tr}(\Sigma^2)\), and \(U=\|\Sigma\mathbf1\|_2^2\). The article derives a polynomial numerator \(B\) with 227 nonzero monomials \(b_{abc}r^ay^bn^c\), of degrees at most \(10,4,6\) in \(r,y,n\) respectively, and the coefficient identity
\[
 [r^k]H=\sum_{a,b,c}b_{abc}n^c g_{k-bn-a},\quad
 g_m=\sum_{j=0}^{\lfloor m/2\rfloor}\binom{j+2}{2}\binom{m-2j+7}{7}
\]
for \(m\ge0\), with \(g_m=0\) for \(m<0\).

For \(n\ge16\), write \(k=Jn+o\), \(J\in\{0,1,2,3\}\), \(0\le o<n\), with \(o\le n-7\) when \(J=3\). For \(o\ge10\), put \(o=10+2i+p\) and \(n=o+\delta_J+2j+z\) for \(i,j\ge0,\ p,z\in\{0,1\}\), \(\delta_J=1\) if \(J<3\) and \(7\) otherwise. For \(0\le o\le9\), fix \(J,o\) and set \(n=16+2i+p\). The argument of each \(g\) has fixed sign and parity on each cell, so the negative coefficient \(f=-[r^k]H\) is a polynomial of degree at most sixteen in each free index. Its Newton identity is
\[
 f(i,j)=\sum_{a,b=0}^{16}\Delta_i^a\Delta_j^b f(0,0)\binom ia\binom jb
\]
with the analogous univariate identity. All 4624 mixed Newton differences in the 16 two-variable cells and all 1360 differences in the 80 one-variable cells are nonnegative, with each constant positive (the smallest is 54240). These are finite exact coefficient identities; direct signs for \(2\le n\le15\) are also checked. Thus \(H<0\) on \(0\le r<1\). This establishes the infinite-size conclusion.

Independent direct construction of the covariance sum polynomials for \(2\le n\le64\) matched all 8064 coefficients, an auxiliary non-proof check.

