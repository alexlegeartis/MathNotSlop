# Random interval heap widths and remaining-life hydrodynamics (2017)

Original source: [Balogh et al., 2017, Conjectures 24 and 25](https://arxiv.org/pdf/1706.01230v1#page=17). [PDF](note.pdf).

## Original problems

In the June 2017 preprint and final journal article, the authors consider independent random intervals $[\min(U,V),\max(U,V)]$, with $U,V$ independent uniforms on $(0,1)$. A parent interval must lie to the left of its child (right endpoint at most the child’s left endpoint), and a parent has at most $k$ children. In the sequence case it must also precede its child chronologically. The width is the least number of such rooted heaps partitioning the intervals. The two conjectures assert that the respective expected widths divided by $n$ tend to $1/(k+1)$ for every fixed $k\ge2$. The source also gives a capacity-$k$ matching formulation and a greedy interpretation of the associated remaining lives.

> “Moreover $c_k=1/(k+1)$.”
>
> “Therefore we conjecture that $d_k=c_k=1/(k+1)$ for all $k\ge2$.”

**Theorem 1**. *Let the intervals be i.i.d. copies of $(L,R)$, $0<L<R<1$, with continuous marginal distribution functions $F_L,F_R$. For any fixed $k\ge1$ set $$g(x)=F_L(x)-kF_R(x),\qquad c(x)=\max_{x\le a\le1}g(a),\qquad c=c(0).$$ In both the sequence and set models, the width $W_n$ satisfies $W_n/n\to c$ almost surely and in $L^1$. Moreover, $$0\le \mathbb EW_n-nc\le
 \begin{cases}
 O((k+1)n^{2/3})&\text{for sequences},\\
 O((k+1)\sqrt n)&\text{for sets}.
 \end{cases}$$ In particular, for uniform endpoint pairs, $c=1/(k+1)$.*



## Proof of the widths

#### Exact matching deficiencies.

Make $k$ indistinguishable outgoing slots at each interval and one incoming demand. An edge from a slot of interval $i$ to demand $j$ is allowed if $R_i\le L_j$, and also $i<j$ in the sequence model. Matchings correspond to the edges of $k$-ary forests: indegrees are at most one, outdegrees at most $k$, and cycles are impossible because endpoints strictly increase along each edge. Thus unmatched demands are roots. This is the source’s capacity-$k$ matching formulation.

For $x\in[0,1]$, retain only demands with $L_j>x$ and source slots with $R_i>x$. Write $D_n(x)$ for the minimum number of unmatched retained demands. Hall’s deficiency form gives $$D_n(x)=\max_{S\subseteq\{j:L_j>x\}}\bigl(|S|-k|N(S)|\bigr),$$ where $N(S)$ denotes the predecessor *intervals*, not their slots. In particular $D_n(0)=W_n$.

For sequences this formula is equivalent to $$D_n(x)=\max_{1\ge a_1\ge\cdots\ge a_n\ge x}
 \sum_{i=1}^n\bigl[
  {\bf1}_{\{x<L_i\le a_i\}}-k{\bf1}_{\{x<R_i\le a_i\}}\bigr].$$ Indeed, given $S$, put $a_i=\max(\{x\}\cup\{L_j:j\in S,\ j\ge i\})$. Every $j\in S$ has $x<L_j\le a_j$. Also $N(S)=\{i:x<R_i\le a_i\}$: a threshold at least $R_i>x$ is attained by some $j\in S$, $j\ge i$, and $j=i$ is impossible because $L_i<R_i$. Conversely, given nonincreasing thresholds, take $S=\{i:x<L_i\le a_i\}$. Any predecessor interval $i$ of a retained $j$ has $x<R_i\le L_j\le a_j\le a_i$; hence its cost in Hall’s formula is at most that in [deficiency]. These two comparisons prove equality. In the unordered model the same argument uses a single threshold $a$, so $$D_n(x)=\max_{a\in[x,1]}\sum_{i=1}^n
 \bigl[{\bf1}_{\{x<L_i\le a\}}-k{\bf1}_{\{x<R_i\le a\}}\bigr].$$

#### Uniform law of large numbers.

For sequences split the sample into $b=\lceil n^{1/3}\rceil$ consecutive blocks with lengths $\ell_B$ differing by at most one. Let $e_{L,B}$ and $e_{R,B}$ denote the uniform deviations of the two empirical marginal CDFs in block $B$ from their population CDFs. For thresholds in [deficiency], write $a^+$ and $a^-$ for their maximum and minimum within that block. The block score is at most $$\ell_B\{c(x)-g(x)+k[F_R(a^+)-F_R(a^-)]
                 +2e_{L,B}+2k e_{R,B}\}.$$ This follows by replacing all left thresholds by $a^+$, all right thresholds by $a^-$, and using $g(a^+)\le c(x)$. The intervals $[a^-,a^+]$ in consecutive blocks are ordered and their interiors are disjoint, so the sum of their $F_R$-increments is at most one. For a lower bound take the same population-maximizing threshold $a\in[x,1]$ in every block. We get, uniformly in $x$, $$\big|D_n(x)-n[c(x)-g(x)]\big|
 \le k\max_B\ell_B+2\sum_B\ell_B(e_{L,B}+k e_{R,B}).$$ In the set case [setdef] gives the simpler bound $2n(e_L+k e_R)$ using full-sample deviations.

The Dvoretzky–Kiefer–Wolfowitz inequality gives $\mathbb E e_{L,B},\mathbb E e_{R,B}\le\sqrt{\pi/(2\ell_B)}$. Hence the expected uniform errors are $O((k+1)n^{2/3})$ and $O((k+1)\sqrt n)$, respectively. A population-maximizing constant threshold at $x=0$ gives $\mathbb E W_n\ge nc$ in both cases. Also, the probability that any block deviation exceeds $\sqrt{3\log n/(2\min_B\ell_B)}$ is at most $4b n^{-3}$, a summable quantity. Therefore Borel–Cantelli gives almost sure uniform convergence of $D_n(x)/n$ to $c(x)-g(x)$, and boundedness gives $L^1$ convergence. The set case uses the same full-sample argument. Since $g(0)=0$, this proves the width theorem. In the uniform endpoint model $F_L(x)=2x-x^2$, $F_R(x)=x^2$, so $g(x)=2x-(k+1)x^2$, with maximum $1/(k+1)$. $\square$

## Remaining-life hydrodynamics

At step $j$ the greedy heap process uses the largest live slot $R_i\le L_j$, if any, then inserts $k$ new slots at $R_j$. For the unordered model, process intervals in order of increasing $R$; any predecessor necessarily has smaller $R$, so the allowed matchings are unchanged. The source identifies the remaining live slots with the remaining lives in its interacting particle model.

This greedy rule maximizes the number of matches even in every truncated system with slots $R>x$, demands $L>x$. To see this, compare to an optimal matching that agrees through the preceding demands. If the next greedy match uses the largest compatible slot $s$ and the optimal matching instead uses $t\le s$, replace $t$ by $s$; if $s$ was used later, use $t$ there instead. The earlier availability and the smaller endpoint of $t$ make it eligible. If the optimal matching left the demand unmatched, move any later match of $s$ earlier, or use $s$ to improve if it was unused. When greedy cannot match, neither can a matching agreeing on prior choices. Induction proves optimality.

In addition, the restriction of the full greedy process to live slots above $x$ exactly agrees with the truncated process. A demand at or below $x$ cannot consume a high slot. A demand above $x$ uses a high slot whenever a compatible one exists, since the algorithm always chooses the largest. The high-slot insertions are identical.

Let $H_n(x)$ count live slots at most $x$ after all $n$ insertions, and put $G_n(x)=\#\{L_i\le x\}-k\#\{R_i\le x\}$. The total number of live slots is $(k-1)n+D_n(0)$, and the number strictly above $x$ is $$k\#\{R_i>x\}-\#\{L_i>x\}+D_n(x).$$ Subtracting gives the exact CDF identity $$H_n(x)=D_n(0)-D_n(x)-G_n(x).$$ The preceding uniform deficiency theorem and uniform empirical CDF convergence therefore yield, almost surely and in $L^1$, $$H_n(x)/n\longrightarrow c-c(x)
 \quad\text{uniformly in }x.$$ For uniform endpoint pairs this simplifies to $$h_k(x)=(k+1)\bigl(x-1/(k+1)\bigr)_+^2,\qquad 0\le x\le1,$$ with density $2(k+1)(x-1/(k+1))_+$ and total mass $k-1+1/(k+1)$. Counts include multiplicity: an interval whose particle retains several lives contributes its remaining number of lives, not merely one.

The entire time process converges uniformly as well. If the interval model is chronological, the normalized live-slot CDF at step $\lfloor sn\rfloor$ converges to $s h_k(x)$. For fixed $s>0$ this is the prefix result. The roots divided by $n$ converge to $s/(k+1)$. Each insertion changes the entire CDF by at most $k+1$ in sup norm and the root count by at most one, so convergence on a finite rational time grid, and then continuity, give convergence uniformly in $(s,x)\in[0,1]^2$.

For the uniform unordered model, the number $N_n(r)$ of intervals with $R\le r$ satisfies $N_n(r)/n\to r^2$ almost surely. The retained intervals are an i.i.d. thinning of the sample, and conditional on retention the rescaled pairs $(L/r,R/r)$ have the original uniform endpoint law. Processing by right endpoint through this step is exactly the greedy set process of these pairs. The theorem thus gives convergence of its normalized CDF to $r^2 h_k(\min(x/r,1))$, and of its normalized roots to $r^2/(k+1)$. The step $\lfloor r^2 n\rfloor$ differs from the cutoff step by $o(n)$, and the bounded-insertion estimate gives the same limits there. Taking $r=\sqrt s$, first on a finite grid and then using continuity, proves uniform convergence to $$s h_k(\min(x/\sqrt{s},1)),$$ with value zero at $s=0$ (the mass is bounded by $ks$), and normalized root count $s/(k+1)$. All these uniform almost sure results imply $L^1$ convergence by boundedness.

## Related Work

The capacity-$k$ matching and greedy choices are from . At $k=1$ the set case follows already from Gallai’s interval minimax theorem (source Proposition 2) and the uniform law of large numbers: the width is the maximum overlap. A caution about the source’s related-work discussion: both versions attribute a $\sqrt n$ width asymptotic to Justicz, Scheinerman and Winkler , but their result concerns the maximum pairwise disjoint family, i.e. interval-order height rather than width. For $k=1$, every heap partition must have at least as many classes as the number of intervals containing $1/2$, already asymptotic to $n/2$ for uniformly random endpoint pairs in either the set or sequence model. Thus at $k=1$ the order is linear, not a transition from $\sqrt n$. Work on heaps of individual points, and on formal-language encodings of interval heaps, is distinct from these interval limits. The new threshold maximization and uniform deficiency theorem resolve the two numbered interval conjectures for their entire stated range and extend to arbitrary continuous endpoint-law marginals. Targeted later-literature and complete 88,129-entry Left to Solve checks found no exact prior for these two limits. The explicit remaining-life CDF is a companion to the source’s adjacent hydrodynamic question (preprint Open Problem 23, final Open Problem 3); we do not claim a marked distribution of the number of remaining lives *per particle*, or a further separate question count.

## AI Usage

OpenAI Dot developed the threshold representation, uniform discrepancy estimates, and high-slot matching projection. It checked the source and related literature and ran a separate exact finite replay of the matching identities (not needed for the proof).

## AI Reviewers

A separate root agent independently checked the primary conjectures, the Hall threshold identities, the DKW estimates, the greedy projection, the exact CDF identity, and the time-process arguments. This is an AI review, not human peer review or formal verification.
