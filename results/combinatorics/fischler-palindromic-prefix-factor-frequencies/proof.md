# Factor Frequencies for Words with Abundant Palindromic Prefixes (2005)

**Original question.** Stéphane Fischler's March 2005 [preprint, §8 p.22](https://arxiv.org/pdf/math/0501420v2#page=22) asks whether letters and all factors have frequencies in words with abundant palindromic prefixes, and whether they can be computed from the directive function. The question is repeated in [v3, §8 p.23](https://arxiv.org/pdf/math/0501420v3#page=23) and the [2006 published article](https://doi.org/10.1016/j.jcta.2005.12.001), p.1300. We answer both parts for the full class, with ordinary prefix frequencies, not uniform frequencies in all translated windows.

**Theorem.** Suppose the palindromic prefix lengths of an infinite word $w$ over an arbitrary alphabet are $0=n_1<n_2<\cdots$ with $n_{i+1}\le2n_i+1$. For every nonempty finite word $u$, the relative occurrence count in the length-$N$ prefix of $w$ converges to $f(u)$ as $N\to\infty$. The limit equals $f(\widetilde u)$, where $\widetilde u$ is the reversal. It is computable to arbitrary precision from finitely many values of the directive function, with effective equality of the letters.

## Palindromic prefixes and occurrence counts

Let $P_i=w[0,n_i)$, let $c_i=|P_i|_u$ count occurrences wholly inside $P_i$ (allowing overlaps), and put $r=|u|\ge1$, $d_i=n_{i+1}-n_i$. Fischler's Theorem 4.14 and Definition 4.15 give the unique directive function $\psi$: if $\psi(i)=k<i$ is an integer, $P_{i+1}=P_i(P_k^{-1}P_i)$; if $\psi(i)=a$ is a letter, $P_{i+1}=P_i a P_i$. The first case consists of two copies of $P_i$ overlapping in $P_k$, with $n_{i+1}=2n_i-n_k$; the second has one central letter and length $2n_i+1$. The overlap description follows from palindromicity directly, since the overlapping central word of the two copies is a palindromic prefix.

In the integer case, counting occurrences in both copies and correcting their overlap gives
$$c_{i+1}=2c_i-c_k+e_i,\qquad 0\le e_i\le r-1.$$
Here $e_i=0$ when $n_k\ge r-1$, since an uncounted occurrence would have to meet both exclusive sides and contain the entire overlap. In general it has at most $r-1$ possible start positions. In the central-letter case $c_{i+1}=2c_i+e_i$ with $0\le e_i\le r$, since every additional occurrence must contain the central letter.

## Contracting suffix means

Let $y_j=(c_{j+1}-c_j)/d_j\in[0,1]$. For $i\ge2$ set
$$
s_{k,i}=\frac{c_i-c_k}{n_i-n_k}=\frac{\sum_{j=k}^{i-1}d_jy_j}{\sum_{j=k}^{i-1}d_j}\quad(1\le k<i),\qquad
I_i=[m_i,M_i]=[\min_{k<i}s_{k,i},\max_{k<i}s_{k,i}].
$$
In particular $c_i/n_i\in I_i$. Put $\delta_i=0$ at integer-overlap steps with $n_{\psi(i)}\ge r-1$ and $\delta_i=r/d_i$ otherwise. Then $\operatorname{dist}(y_i,I_i)\le\delta_i$: in the integer case $y_i=s_{\psi(i),i}+e_i/d_i$, and in the central-letter case
$$y_i=\frac{c_i}{n_i}+\frac{e_i-c_i/n_i}{n_i+1}.$$
The last numerator has absolute value at most $r$.

If $n_i\ge2r$, then
$$\sum_{j\ge i}\delta_j\le \frac{6r}{n_i}.$$
Indeed every exceptional step has $d_j\ge n_j/2$ and grows the length by at least $3/2$, so the contributions are bounded by the geometric series with first term $2r/n_i$ and ratio $2/3$.

Let $z_i$ be the nearest point in $I_i$ to $y_i$, $t_i=n_i/n_{i+1}$, and $W_i=M_i-m_i$. The new suffix means consist of $y_i$ and
$$s_{k,i+1}=\frac{n_i-n_k}{n_{i+1}-n_k}s_{k,i}+\frac{d_i}{n_{i+1}-n_k}y_i,\quad k<i.$$
The first weight is at most $t_i$. With $y_i$ replaced by $z_i$, all these means lie in $[z_i+t_i(m_i-z_i),z_i+t_i(M_i-z_i)]$. As the replacement changes each by at most $\delta_i$,
$$I_{i+1}\subset I_i+[-\delta_i,\delta_i],\qquad W_{i+1}\le t_iW_i+2\delta_i.$$
The product $\prod_{j=i_0}^{i-1} t_j=n_{i_0}/n_i$ tends to zero for fixed $i_0$. Iteration yields $\limsup_{i\to\infty}W_i\le2\sum_{j\ge i_0}\delta_j$, so $W_i\to0$ on taking $i_0\to\infty$. All ratios $c_j/n_j$ with $j\ge i$ belong to $I_i+[-\sum_{h\ge i}\delta_h,\sum_{h\ge i}\delta_h]$, whose diameter tends to zero. Hence they converge to a unique limit $f(u)$.

## Effective certificate

The explicit finite rational interval
$$\left[m_i-\frac{6r}{n_i},\,M_i+\frac{6r}{n_i}\right]\cap[0,1]\qquad(n_i\ge2r)$$
contains $f(u)$ and has diameter tending to zero. The directive values through $i-1$ determine the finite palindromic prefixes and all their integer occurrence counts. For any positive rational tolerance, obtain sufficiently many directive values that the displayed interval has diameter smaller than twice the tolerance. Its midpoint gives a certified approximation, and termination follows from the width estimate. No uniform bound on the required number of directive values is asserted. The palindrome equality $|P_i|_u=|P_i|_{\widetilde u}$ implies the same limit and certificates for the reversed factor.

## All prefix lengths

Write $C_v(N)=|w[0,N)|_v$ for $v=u,\widetilde u$, with $C_v(0)=0$, and $f=f(u)=f(\widetilde u)$. Define
$$E=\limsup_{N\to\infty}\max_{v\in\{u,\widetilde u\}}|C_v(N)/N-f|.$$
If $E>0$, pass to a sequence $N\to\infty$ attaining it with one fixed $v$. Choose $i$ with $n_i\le N<n_{i+1}$. The count increases by between zero and $N-n_i$, and therefore
$$|C_v(N)-fN|\le |C_v(n_i)-fn_i|+N-n_i.$$
As the first term is $o(n_i)$, eventually $N\ge(1+\eta)n_i$ on the chosen sequence, for a fixed $0<\eta<1$. Put $M=n_{i+1}-N$. Palindromicity identifies the suffix of length $M$ of $P_{i+1}$ with the reversal of the prefix of length $M$. Counting the occurrences wholly on each side of the cut gives
$$C_v(n_{i+1})=C_v(N)+C_{\widetilde v}(M)+b,\quad0\le b\le r-1.$$
Thus
$$|C_v(N)-fN|\le|C_v(n_{i+1})-fn_{i+1}|+|C_{\widetilde v}(M)-fM|+r-1.$$
Here $n_{i+1}/N\le2+o(1)$, and $\limsup M/N\le(1-\eta)/(1+\eta)<1$. For each $\epsilon>0$, the definition of $E$ gives a constant $K_\epsilon$ with $|C_{\widetilde v}(M)-fM|\le(E+\epsilon)M+K_\epsilon$ for every $M\ge0$, including bounded $M$. Divide by $N$, take the limsup and send $\epsilon\downarrow0$. This yields $E\le E(1-\eta)/(1+\eta)<E$, a contradiction. Hence $E=0$. The certified limits along palindromic prefixes are the ordinary full prefix frequencies.

## Earlier results

[Justin and Pirillo (2002), §6](https://doi.org/10.1016/S0304-3975(01)00207-9) prove strong factor frequencies for episturmian words. Fischler's Proposition 6.2 gives a ratio limit for solutions of the length recurrence when $\delta(w)=\limsup n_{i+1}/n_i<2$. This already implies palindromic-prefix frequency existence there, since eventually overlap lengths go to infinity and $n'_i=n_i+c_i$ solves the same recurrence. Thus the strict-$2$ case has an immediate partial antecedent in the source itself. The contraction here handles unbounded lookback and the full $\delta(w)=2$ case.

[Monteil and Marcus (2006), §4](https://arxiv.org/abs/math/0603354) prove unique ergodicity for multi-scale quasiperiodic words. If all sufficiently late extensions are by overlap, every sufficiently late palindromic prefix covers all later prefixes by induction, so their theorem also covers that subclass. The present proof imposes no such restriction, treats central-letter insertions including arbitrary infinite alphabets, and supplies a directive-dependent certificate. No absolute novelty of the constituent count recurrence or the episturmian special case is claimed.

Independent mathematical and source review by a separate OpenAI Dot researcher passed; scoped priority search found no exact prior for the full question. No external refereeing or formal verification is claimed.
