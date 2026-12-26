# Proof

We resolve the exact conjecture on printed p. 30 of Nevai's 2013 talk negatively. The recurrence is \(n=x_n(x_{n-1}+x_n+x_{n+1}+K)\), with a prescribed real boundary and all entries after it positive.

For any starting index \(m\), real \(x_{m-1}=c\) and coefficient \(K\), minimize
\[
 \sum_{n=m}^N(z_n^2/2+Kz_n-n\log z_n)+cz_m+
 \sum_{n=m}^{N-1}z_nz_{n+1}
\]
over positive coordinates. The one-variable terms are coercive at both endpoints, and cross terms are nonnegative, so a minimizer exists. It satisfies the recurrence with terminal boundary zero; the Hessian has diagonal \(d_n=1+n/z_n^2\) and adjacent off-diagonals 1, and is positive semidefinite. For fixed \(n>m\), the recurrence implies \(z_n\le(-K+\sqrt{K^2+4n})/2\), with \(K+c\) replacing \(K\) for \(n=m\). The neighbor bounds then imply positive lower bounds index by index. Diagonal compactness produces an infinite positive tail with every finite principal Hessian positive semidefinite.

Take \(K=-k\) for any \(k\ge100\), \(t=1/4\), prescribe \(x_2=tk\), and use this minimizer tail at \(m=3\). All \(x_n/k\le1+n/k^2\) for \(n\ge3\). Put \(a=x_3/k,\ u=x_4/k,\ c=x_5/k\); the exact equations give \(a+u=3/4+3/(k^2a)\), \(c=1/4-3/(k^2a)+4/(k^2u)\). If \(a,u\ge1/25\), then \(c\ge97/400\), and all three Hessian diagonal excesses at 3,4,5 are at most \(1/4\). The vector \((1,-\sqrt2,1)\) then has negative Rayleigh quotient, contrary to PSD. Thus \(a<1/25\) or \(u<1/25\).

Extend backwards to \(x_1=k-x_2-x_3+2/x_2=x_4+2/x_2-3/x_3\).

* If \(a<1/25\), then \(x_1/k>71/100\) and \(3/(kx_3)<291/1000\), so \(kx_3>10\) and \(k^2/d_3>35\). The full Hessian on \((1,-1,1/d_3)\) at sites 1,2,3 gives \(Q_A=1/x_1^2+2/x_2^2-1/d_3\). Therefore \(k^2Q_A<(100/71)^2+32-35<-1\).
* If \(u<1/25\), then \(71/100<a<751/1000\), \(4/(kx_4)<792/1000\), and \(kx_4>5\). Hence \(kx_1>5+8-300/71>8\) and \(k^2/d_1>63\). The Hessian on \((-1/d_1,1,-1,1/d_4)\) gives \(Q_B=2/x_2^2+3/x_3^2-1/d_1-1/d_4\), so \(k^2Q_B<32+3(100/71)^2-63<-25\).

Set the fixed boundary \(b=1/x_1-x_1-x_2+k=x_3-2/x_2+1/x_1\). In each case \(kx_3>8\), so \(b>0\). This yields an all-positive sequence satisfying the whole recurrence. Repeat the variational construction from \(m=1\) with this same boundary to obtain another positive solution with positive semidefinite finite Hessians. The negative direction distinguishes the first solution from the second. Different solutions with an identical boundary must have distinct \(x_1\) by the forward recurrence. This refutes the original claim with explicit coefficient threshold \(K\le-100\). The boundary is determined implicitly by the tail. See note.tex for the complete details.

