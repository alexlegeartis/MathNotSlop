# Proof

Two integers interlock if the divisors larger than one of either are strictly separated by divisors of the other. We prove that the number of integers up to \(x\) having such a partner is \(o(x)\), the Erdős–Hall question of 1978.

For an interlocking pair with at least five divisors in one member, neither nonunit list contains a shared value: the nearest predecessor or successor of a shared value would violate strict separation. Thus the lists alternate and their lengths differ by at most one, as in Cambie–van Doorn's Lemma 1.

Write \(a_i\) for the increasing divisor list of \(a\), \(t=\tau(a)\), and \(g_i(a)=a_{i+1}/a_i\). The reciprocal identity is \(a_i a_{t+1-i}=a\), hence \(g_i(a)=g_{t-i}(a)\).

**Equal counts.** If \(a<b\), with both counts \(t\), then \(a_i<b_i<a_{i+1}\) for \(2\le i\le t-1\). Put \(r_i=b_i/a_i\). We have \(r_i r_{t+1-i}=b/a\), so
\[
 b/a>r_2\ge1+1/a_2.
\]
For \(3\le i\le t-2\), the product of the inequalities \(r_i<g_i(a)\), \(r_{t+1-i}<g_{i-1}(a)\) gives \(b/a<a_{i+1}/a_{i-1}\). Since \(b_{i-1}<a_i\) and \(b_{t-i}<a_{t+1-i}\), the analogous bounds \(r_i<g_{i-1}(b)\), \(r_{t+1-i}<g_i(b)\) give \(b/a<b_{i+1}/b_{i-1}\). These bounds apply to either member's tight triple.

**Unequal counts.** The longer list belongs to the larger integer \(a>b\), with \(t\ge5\) and \(\tau(b)=t-1\). Then \(a_i<b_i<a_{i+1}\). For \(2\le i\le t-2\), both \(i,t-i\) are valid indices, and
\[
 b=b_i b_{t-i}>a_i a_{t-i}=a a_i/a_{i+1},
\]
so \(a/b<a_{i+1}/a_i\). In particular if either member has third divisor at most \(P\), then \(a_3\le P\) (using \(a_3<b_3\) if necessary), both least primes are at most \(P\), and \(a/b<P\).

**Density facts.** For every \(\varepsilon>0\), one can fix \(P\) so that fewer than an upper density \(\varepsilon\) of integers have fewer than two distinct prime factors at most \(P\): the divisibility indicators for finitely many primes have independent Bernoulli limiting laws by CRT, and the mean tends to infinity with \(P\), so Chebyshev applies. Thus outside that exception the third divisor is at most \(P\).

Maier–Tenenbaum (2009), Theorem 1.4, gives \(\Delta(n)\ge(\log\log n)^{\gamma+o(1)}\) almost everywhere for \(\gamma>0\), where \(\Delta(n)\) is the maximum number of divisors in any logarithmic interval of length one. Partition an interval witnessing \(\Delta(n)\) into a fixed number \(M\) of subintervals with \(e^{1/M}<1+1/P\). Eventually one contains at least six divisors. After removing possible endpoints \(1,n\), it contains three globally successive divisors with interior middle index and ratio \(<1+1/P\).

For every fixed \(K\), almost all \(n\) have no divisor in \([\sqrt n/K,K\sqrt n]\). Indeed if \(n\le x\) has one, write \(n=uv\) with \(u,v\le Y=K\sqrt x\). By Hardy–Ramanujan, only \(o(Y)\) factors have \(\Omega(u)<(1-\delta)\log\log Y\), for \(\delta=1/10\) (discard \(u\le\sqrt Y\) when transferring the normal-order estimate). Products with such a factor come from \(o(Y^2)=o(x)\) pairs. All other products have \(\Omega(n)\ge2(1-\delta)\log\log Y>(1+\delta)\log\log x\), also exceptional by Hardy–Ramanujan.

**Conclusion.** Fix \(\varepsilon\) and choose \(P\) as above. Exclude its exceptional set of upper density \(<\varepsilon\), the density-zero exceptions to tight triples and the absence of central divisors for \(K=P^{3/2}\), squares, and finitely many small integers. For a remaining \(n\), an interlocking partner with equal divisor count is impossible because the ratio must exceed \(1+1/P\), but the tight triple forces it smaller. An unequal-count partner \(m\) is a square since \(n\) is not, and its least prime \(p\le P\) and size satisfy \(n/P<m<Pn\). Its three distinct divisors \(\sqrt m/p,\sqrt m,p\sqrt m>1\) then lie inside \([\sqrt n/P^{3/2},P^{3/2}\sqrt n]\), which contains no divisor of \(n\). This also violates interlocking. Thus \(\limsup A(x)/x\le\varepsilon\); let \(\varepsilon\to0\).
