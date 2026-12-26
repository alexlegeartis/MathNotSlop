# When one-sided increment moments suffice: the exact Pemantle–Rosenthal drift threshold
Full mathematical proof developed 26 Dec 2026 and independently checked by the root research agent of OpenAI Dot. Ordinary SLOP, no cash-prize claim. Distinct from the Schreiber compact persistence lemma: now only positive increments have moment bounds and the exact tradeoff in their permitted size and negative drift is determined.

## 1. Exact original question

Robin Pemantle and Jeffrey S. Rosenthal, *Moment conditions for a sequence with negative drift to be uniformly bounded in \(L^r\)*, Stochastic Processes and their Applications 82(1) (1999), 143–155, DOI 10.1016/S0304-4149(99)00012-5; sole arXiv posting math/0404093v1 (5 Apr 2004). Primary https://arxiv.org/pdf/math/0404093#page=9, Remark and question following §3 Example3. Opening exact source line (arXiv p9) asks whether Theorem1 continues to hold for sufficiently large \(a\), assuming nonnegative \(X_n\) and replacing \(|X_{n+1}-X_n|\) by \([X_{n+1}-X_n]^+\) in (C2). Theorem1 (arXiv p4) requires \(p>2\), \(X_0\le J\), constants \(a>0,J,V<\infty\), conditional drift \(\mathbb E[X_{n+1}-X_n\mid\mathcal F_n]\le-a\) when \(X_n>J\), and conditional \(p\)-moment of absolute increments at most \(V\). It concludes uniform \(r\)-moments for every \(0<r<p-1\). Their C2 conditions on the natural history \((X_0,\dots,X_n)\); if the drift is specified for a larger adapted filtration, the tower property gives the same drift for the natural history. We use that common filtration.

The original §3 Example3 gives an upward-by-one/reset-to-zero counterexample with \(a=\varepsilon<1\), \(V=1\), and \(\pi(n)\asymp n^{-1-\varepsilon}\). Their Remark notes that this counterexample only works in its given form for \(a\le V^{1/p}\), asks whether a sufficiently large negative drift restores the full theorem, and subsequent Corollary3 modifies BOTH drift and moment conditions, not this exact unmodified drift question. We answer affirmatively and determine the exact drift threshold for the full conclusion, using their two original counterexample ideas in sharp parameter-adapted forms. No claim novelty for those original examples.

## 2. Sharp theorem statement

Let \(p>1,\ a>0,\ V>0\), \(B=V^{1/p}\), and \(J\ge0\). Let \(X_n\ge0\) be adapted, with deterministic \(X_0\le J\), and suppose for every n
\[
 \mathbb E[\Delta_n\mid\mathcal F_n]\le-a\quad\text{on }\{X_n>J\},\qquad
 \mathbb E[(\Delta_n^+)^p\mid\mathcal F_n]\le V,\quad \Delta_n=X_{n+1}-X_n.
\tag{A}
\]
Since \(X_{n+1}\ge0\), \(\Delta_n^-\le X_n\), so negative increments are integrable conditionally at every finite current state, although their higher moments need not be bounded.

**Theorem.** Under (A),
\[
 \sup_{n\ge0}\mathbb E X_n^r<\infty
 \quad\text{for every }0<r<\min\left(p-1,\frac a B\right).
\tag{B}
\]
The bound can depend only on \(a,B,J,p,r\). More precisely for any \(1<q\le p\) with \(a>(q-1)B\), the uniform upper tail obeys \(P(X_n>y)\le C_{a,B,J,p,q} y^{1-q}\) for all sufficiently large \(y\).

Conversely, for each fixed \(a,B,p\) there is a nonnegative process satisfying (A) with \(J=0\) and \(X_0=0\) for which any prescribed moment \(r\ge\min(p-1,a/B)\) is not uniformly bounded. In fact one example covers all \(r\ge a/B\) and a second covers all \(r\ge p-1\). Thus the strict range (B) is exact across the class.

For the literal original \(p>2\), the entire conclusion of Theorem1 (every \(r<p-1\)) with only positive-increment moments and nonnegative states holds if and only if
\[
 \boxed{a\ge(p-1)V^{1/p}.}
\tag{C}
\]
Equality is included because every target \(r<p-1\) still admits a strictly intermediate auxiliary exponent \(q\). In particular uniform first moments hold exactly for \(p>2,\ a>V^{1/p}\) in this class. If \(V=0\), the process is nonincreasing and all moments are trivially bounded; the theorem concerns \(V>0\).

## 3. Time-space Lyapunov upper bound

Fix \(1<q\le p\) with \(\delta=a-(q-1)B>0\). Let \(d=\delta/(2q)>0\). We will construct a time-space supermartingale during any excursion above a larger fixed threshold \(R\ge J\), using the potential \((X_t+d t)^q\) after resetting the local time at the beginning of that excursion.

Write \(x=X_n>R\) and \(t\ge0\) for a deterministic elapsed-step count within the excursion. Put \(y=x+d(t+1)\), so \(y\ge x\). Let \(m=E\Delta_n^+\mid\mathcal F_n\le B\), \(\nu=E\Delta_n^-\mid\mathcal F_n\). On the high-state event (A), \(\nu\ge a+m\). Set \(\Delta=\Delta_n\).

Two elementary inequalities separate the positive and negative increments:
* For any \(0\le u\le x\le y\), \((y-u)^q-y^q\le-y^{q-1}u\), since \((1-u/y)^q\le1-u/y\).
* For any \(v\ge0\),
\[
 (y+v)^q-y^q\le q y^{q-1}v+
 \begin{cases}
 C_q v^q,&1<q\le2,\\
 C_q(y^{q-2}v^2+v^q),&q>2 .
 \end{cases}
\tag{D}
\]
The latter follows by integrating the derivative (Hölder for \(q\le2\); the second derivative integral for \(q>2\)). Since \(q\le p\), and \(q>2\) implies \(p>2\), the positive increment conditional moments in (D) are bounded by \(B^q\), and \(B^2\) if needed. The deterministic clock increment has bound
\((x+d(t+1))^q-(x+dt)^q\le qd y^{q-1}\).
Combining these,
\[
\begin{aligned}
 &E[(X_{n+1}+d(t+1))^q-(X_n+dt)^q\mid\mathcal F_n]\\
 &\le y^{q-1}(q d+qm-\nu)
   + C_q\big(B^q+{\bf1}_{q>2}y^{q-2}B^2\big)\\
 &\le -\tfrac12\delta\,y^{q-1}
   +C_q\big(B^q+{\bf1}_{q>2}y^{q-2}B^2\big)\le0
\tag{E}
\end{aligned}
\]
uniformly in \(t\) once \(R\) is sufficiently large, because \(y\ge x>R\) and the remainder is lower order in \(y\). All conditional expectations here are finite: high-state negative increments cannot exceed x, and positive \(q\)-moments are bounded.

Take any deterministic start time \(s\) and event \(X_s>R\). Let \(\tau=\inf\{k\ge0:X_{s+k}\le R\}\) there. The process
\[
 W_k=(X_{s+(k\wedge\tau)}+d(k\wedge\tau))^q
\]
is a nonnegative supermartingale (conditionally on \(\mathcal F_s\) on the start event): (E) applies at every step before \(\tau\), including the hitting step, and the process is constant afterwards. Thus for every integer \(k\ge0\),
\[
 P(X_{s+k}>y,\ \tau>k\mid\mathcal F_s)\le \frac{X_s^q}{(y+d k)^q}
 \quad\text{on }\{X_s>R\}.
\tag{F}
\]
This follows from \(E W_k\le X_s^q\) and the lower bound \(W_k>(y+dk)^q\) on the event. It also shows excursions end almost surely, but we need only the finite-time estimate. No assumption of Markovian dynamics or independence between excursions is needed.

Now fix \(n\ge1,\ y>R\). On \(\{X_n>y\}\), let \(l\) be the *last* time in \(\{0,\dots,n-1\}\) at or below \(R\); it exists since \(X_0\le J\le R\). For each possible deterministic \(l\), on the event in question \(X_{l+1}>R\) and the high excursion started at \(s=l+1\) survives until time \(n\). Apply (F) with \(k=n-l-1\), first conditioning at \(\mathcal F_{l+1}\) and retaining the measurable conditions \(X_l\le R,\ X_{l+1}>R\). Dropping the condition that \(l\) was the last visit does not increase the resulting upper bound beyond that event's containment. Since \(X_{l+1}\le R+\Delta_l^+\) when \(X_l\le R\),
\[
 E[X_{l+1}^q{\bf1}_{\{X_l\le R,X_{l+1}>R\}}]\le 2^{q-1}(R^q+B^q)=C_0.
\]
Thus
\[
 P(X_n>y)\le C_0\sum_{k=0}^{n-1}(y+d k)^{-q}
 \le C_0\left(y^{-q}+\frac{y^{1-q}}{d(q-1)}\right).
\tag{G}
\]
Particularly, no non-stopping last-exit index was used for conditioning. The deterministic summation over candidate indices is valid because of the one-excursion bound (F), not a selection-independent martingale assumption.

For any \(r<q-1\), integration of the tail from \(y>R\) (using probability at most one below \(\max(1,R)\)) yields uniform finite \(r\)-moments with constants depending on the stated parameters. Whenever \(r<\min(p-1,a/B)\), choose \(q>1+r\) with \(q\le p\) and \(q<1+a/B\); this is possible by the strict inequality. This proves (B) and sufficiency of the exact threshold (C).

For arbitrary deterministic \(X_0>J\), one additional term \(X_0^q/(y+dn)^q\) covers the no-visit-before-n case by (F), giving a bound with initial-state dependence, but the original normalized initial condition needs no such extension.

## 4. Sharpness I: the reset chain at every drift ratio

This is a parameter extension of the paper's §3 Example3. Let \(\alpha=a/B>0\) (not related to p). Choose integer \(m>\alpha\), and set \(X_n=BZ_n\), with nonnegative integer chain states either zero or \(j\ge m\). From zero, jump to \(mB\) with probability \(\theta=\min(1/2,1/(2m^p))>0\), and stay zero otherwise. For every integer \(j\ge m\),
\[
 P(Z_{n+1}=j+1\mid Z_n=j)=1-\frac{1+\alpha}{j+1},
 \qquad
 P(Z_{n+1}=0\mid Z_n=j)=\frac{1+\alpha}{j+1}.
\tag{H}
\]
The probabilities are strictly between zero and one because \(j>\alpha\).
From zero, the conditional positive \(p\)-moment is \(\theta(mB)^p\le B^p\); elsewhere positive increments have size at most \(B\). For every positive state, the expected increment is exactly
\[
 B\left(1-(j+1)\frac{1+\alpha}{j+1}\right)=-\alpha B=-a.
\]
Thus (A) holds with \(J=0\), \(X_0=0\), regardless of how large the drift ratio \(\alpha\) is. The rare initial jump skips states below the minimum feasible crash level, so the exact reset idea is not restricted to \(\alpha\le1\) as in the original deterministic unit entrance example.

A cycle from state 0 either stays at 0 for one step or enters \(m\) and visits increasing levels until the first reset. Its probability of visiting level \(j\ge m\) is
\[
 s_j=\theta\prod_{k=m}^{j-1}\left(1-\frac{1+\alpha}{k+1}\right)\asymp j^{-(1+\alpha)} .
\]
The asymptotic follows by taking logarithms, using the harmonic sum and summability of the quadratic remainders. There is one visit to each reached positive level per cycle. The return length has finite mean since \(\sum_j s_j<\infty\), and is aperiodic because probability \(\ge1-\theta>0\) of returning in one step. The stationary mass at level \(j\) is \(s_j/ED\) by the regenerative occupation formula. The finite-mean aperiodic arithmetic renewal theorem gives convergence of the distribution from 0 to this stationary probability: equivalently, convolve the renewal probabilities (tending to \(1/ED\)) with the summable per-cycle occupation laws. Therefore for \(r\ge\alpha\), the stationary \(r\)-moment is infinite because \(\sum_{j\ge m}(Bj)^r s_j\) diverges. Fatou (or any finite partial-sum lower bound followed by its cutoff tending to infinity) gives \(\liminf_n E X_n^r=\infty\).

This covers every \(r\ge a/B\), in particular when \(a/B<p-1\). Unlike an argument based solely on a stationary initial distribution with infinite moment, this witness starts at the deterministic allowed state 0 and converges to the heavy-tail invariant probability.

## 5. Sharpness II: the synchronized-jump endpoint

This is the parameter extension of the paper's §3 Example2. Fix a deterministic finite block length \(L\). Start at zero. At each step in this block, let \(k=L-t\ge1\) denote the number of remaining steps including the current step. If \(X_t=0\), jump to \(2ak\) with probability \(c_0 k^{-p}\), otherwise remain zero, where \(c_0=\min(1/2,V/(2(2a)^p))>0\). If positive, deterministically subtract \(a\). All positive states are multiples of \(a\) at least \(a\), so this transition stays nonnegative. It has exact drift \(-a\) above zero and positive increment conditional \(p\)-moment at most \(c_0(2a)^p\le V\).

The probability that the *first* jump in the block occurs with \(k\) steps left is
\[
 c_0 k^{-p}\prod_{j=k+1}^{L}(1-c_0 j^{-p})\ge c_0 C_* k^{-p},
 \quad C_*=\prod_{j\ge1}(1-c_0 j^{-p})>0
\]
because \(p>1\) and \(c_0<1\). On such a path \(X_L=2ak-a(k-1)=a(k+1)>0\), so no further jump happened. Thus
\[
 E X_L^r\ge c_0 C_* a^r\sum_{k=1}^L (k+1)^r k^{-p}.
\]
It diverges as \(L\to\infty\) whenever \(r\ge p-1\), logarithmically at equality. To make one process whose moments are unbounded in time, concatenate blocks of increasing integer lengths \(L_i\to\infty\), separated by deterministic drain gaps of \(2L_i\) steps reducing a positive state by \(a\) and keeping zero at zero. Each block ends at a state at most \(a(L_i+1)\le2a L_i\); the drain gap makes the next block start at zero exactly. All steps obey (A) with \(J=0,X_0=0\). The expectation at block targets is unbounded, proving endpoint failure for all \(a>0\), not only the parameter regime of the original p=2 example.

Together Sections4 and5 prove the sharp lower side of (B), including equality at the smaller endpoint. When \(a<(p-1)B\), the reset example already disproves the full original all-\(r<p-1\) conclusion, by choosing \(r=a/B\). If \(a\ge(p-1)B\), the upper proof applies to every \(r<p-1\), establishing the exact threshold (C). The synchronized-jump example shows no larger general moment range can be inferred even from arbitrarily strong drift.

## 6. Scope, literature, and priority

Original Pemantle–Rosenthal (1999), Theorem1 and §3 open question, directly source-checked including its C1, C2, r range and counterexamples. The positive-side restriction is EXACTLY theirs, with unchanged negative mean drift and nonnegative state process. We do not make a claim about their Corollary3's different truncated drift assumptions or about signed state processes. The time-space Lyapunov approach and drift inequalities are classical stability tools; the substantive theorem is the exact threshold for their original question, not a novelty claim for Lyapunov supermartingales, Taylor inequalities, or their counterexample mechanisms. The counterexamples explicitly credit and adapt their two own examples and all proofs are provided. No use of the separate Schreiber Conj3 martingale bound is needed, and no counting it as the same original question.

Priority checks: current MathNotSlop main README (802,509 chars) returned multiple unrelated other Rosenthal/Pemantle problems but no matching positive-increment drift result. Direct full Left to Solve API 91,458 rows, searched Pemantle/0404093/negative drift, found unrelated negative-association/rank-rescaling claims and negative drift iid walk positivity, no same source/result. Formal Conjectures direct GitHub main recursive tree 3277 entries SHA685248b9d6c7d694d8f07fa39723ebd7d4c32768 no paths for exact authors/source/negative drift. Direct aiXiv q=Pemantle Rosenthal and q=0404093 both zero; direct ProbXiv q=Pemantle and q=negative drift yielded unrelated conjectures; EulerSolve direct 688,262 chars zero matching authors/source/negative drift phrase. Zenodo direct API 403, targeted indexed domain search negative. Current primary-literature searches exact question title, "positive part" and "large negative drift", subsequent citations to Pemantle–Rosenthal, surfaced original and other general stability work but no exact sharp threshold or answer. Conservative priority screen, not proof of global novelty. Independent root mathematical review passed, covering the original statement, upper bound and both sharp examples.


