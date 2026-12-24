#### Original problem.

For $k\ge2$, let $\Sigma_k=\{0,\ldots,k-1\}$. A word $w\in(\Sigma_k^2)^*$ represents a pair of nonnegative integers by its two projections $\pi_1,\pi_2$, using the most significant digit first and simultaneous leading zero padding as needed. When the second integer is positive, put $\operatorname{quo}_k(w)=[\pi_1(w)]_k/[\pi_2(w)]_k$. Schaeffer and Shallit [@schaeffer2012 §7, p. 15 of the December 2011 preprint] ask whether the conclusions on $\sup_{w\in L}\operatorname{quo}_k(w)$ for regular $L$ extend to context-free $L$. Their Theorem 12 and Corollary 13 establish rationality or infinity and exact computability in the regular case.

::: theorem
**Theorem 1**. *Let $L$ be any nonempty context-free language of base-$k$ digit-pair words with positive denominators. Its quotient supremum is rational or $+\infty$, and is effectively computable from a grammar and $k$. If finite, the supremum is either the quotient of a finite word of $L$, or is represented by an ultimately periodic infinite digit-pair word in the infinite prefix closure of the canonically trimmed language.*
:::

::: proof
*Proof.* Remove simultaneous leading zero pairs by a finite-state transduction (preserving the language's context-freeness and quotient set). We thus assume that all initial pairs differ from $(0,0)$. All context-free operations below are effective; in particular prefix closure is right quotient by the regular language $(\Sigma_k^2)^*$.

For a finite or infinite word define $A(w)=\sum_{i\ge1} a_i k^{-i}$ and $B(w)=\sum_{i\ge1} b_i k^{-i}$, with omitted digits zero, where $(a_i,b_i)$ are the digit pairs. Then $\operatorname{quo}_k(w)=A(w)/B(w)$ for finite words.

The supremum is infinite exactly when the initial zero runs in the second projection are unbounded. Indeed $m$ leading zero denominator digits force $B(w)\le k^{-m}$ and $A(w)\ge k^{-1}$; a uniform bound on such runs bounds $B(w)$ below. This is decidable by testing infinitude of the intersection of the context-free prefix closure with $(\Sigma_k\times\{0\})^*$.

Suppose the supremum $\alpha$ is finite. There is a uniform positive lower bound on $B(w)$. If a finite word realizes $\alpha$, it is rational. Otherwise a sequence of maximizing words of lengths tending to infinity has an infinite prefix limit $x$, by diagonal compactness. Let $X$ be the compact set of infinite words each of whose finite prefixes extends to a word of $L$. The denominator bound persists throughout $X$; both fractions are continuous in the product topology. Hence $A(x)/B(x)=\alpha$, and every $y\in X$ has $A(y)/B(y)\le\alpha$.

Take a productive Greibach normal form grammar [@greibach1965] generating $L$: every production is $C\to a C_1\cdots C_m$, with one terminal $a$. The tree of finite leftmost derivations emitting prefixes of $x$ is finitely branching and has arbitrarily large depth; by König's lemma there is an infinite leftmost derivation producing $x$. Every finite prefix of any infinite productive derivation extends to a word of $L$.

The infinite derivation has a nonreturning ancestral spine. At each node of this spine, select the first child whose expansion never finishes, so that all earlier children have completed their expansions in finitely many steps. Every node along the spine is reached at a finite time. Some variable $C$ repeats along the spine. If $u$ is the terminal prefix emitted before the first occurrence and $v$ is the word emitted while descending to the repeated occurrence, then $v\ne\epsilon$ and the finite leftmost expansion has the form $C\Rightarrow^*vC\beta$ for a variable stack suffix $\beta$. From the second occurrence the infinite continuation emits a word $z$ and never reaches its trailing stack. Consequently for every $j\ge0$, $x_j=uv^jz$ is the output of a valid infinite leftmost derivation, all in $X$, with $x_1=x$. This pumping argument is along nested nonreturning occurrences, not an arbitrary repeated stack top.

Set $D(w)=A(w)-\alpha B(w)$ and $\delta=k^{-|v|}\in(0,1)$. We have $D(x_j)\le0$ and $D(x_1)=0$. But $$D(x_{j+1})-D(x_j)=k^{-|u|}\delta^j
 \bigl(D(v)-(1-\delta)D(z)\bigr).$$ The differences have the same sign for all $j$; the interior maximum at $j=1$ forces them all to vanish. Passing to the limit, $D(uv^\infty)=0$. Both projected fractions of $uv^\infty$ are rational and the denominator is positive. Thus $\alpha$ is rational.

It remains to compute $\alpha$ exactly. For a rational $r=P/Q\ge0$, $P,Q$ integral and $Q>0$, the language $\{\operatorname{quo}_k(w)>r\}$ is regular (also Lemma 7(a) of [@schaeffer2012]). In fact maintain $d=Q[\pi_1(w)]_k-P[\pi_2(w)]_k$ for the prefix read so far; update $d\mapsto kd+Qa-Pb$. Once $|d|>P+Q$, its sign can never change or reenter this interval, so a two-sided capped finite-state accumulator suffices. Context-free intersection with this regular language, followed by emptiness testing, decides whether $\alpha\le r$.

If the supremum is finite, enumerate two kinds of candidates in parallel: quotients of words in $L$, and quotients of ultimately periodic words $uv^\infty\in X$, $v\ne\epsilon$. For the second kind, test whether $\operatorname{Pref}(L)\cap uv^*$ is infinite, which is equivalent to $uv^\infty\in X$. Every candidate is rational and at most $\alpha$; at least one equals $\alpha$, by the argument above. Return the first candidate for which the upper-bound test succeeds. This terminates and gives the exact rational value. ◻
:::

::: theorem
**Theorem 2**. *For infinite $L$ in canonical representations, the largest length-special point $$\lambda=\lim_{N\to\infty}\sup\{\operatorname{quo}_k(w):w\in L,\ |w|\ge N\}$$ is rational or $+\infty$ and effectively computable.*
:::

::: proof
*Proof.* The unbounded case of the preceding theorem also gives $\lambda=+\infty$. In the bounded case, compactness gives $\lambda=\max_{x\in X}A(x)/B(x)$: every $x\in X$ is approached by extensions with lengths tending to infinity, and a maximizing long-word sequence has an infinite prefix limit. Exactly the same nonreturning-spine pumping proof gives an ultimately periodic maximizer.

To obtain an upper-bound test for $\lambda$, put $$E=\{u:u\text{ extends to arbitrarily long words in }L\}=\operatorname{Pref}(X).$$ This language is effectively context-free. Indeed, use the productive Greibach grammar to simulate exactly $|u|$ leftmost steps nondeterministically on input $u$. Only finitely many residual variable stacks are possible at that time. A stack has arbitrarily long completions precisely when it contains a variable whose generated context-free language is infinite; determine these variables by the usual infinitude test. A pushdown automaton can check whether the residual stack contains one of them, after having read $u$.

For $r=P/Q$, let $C_r$ be the regular language of prefixes with integer difference $d(u)=Q[\pi_1(u)]_k-P[\pi_2(u)]_k>P$. The minimum fractional contribution of any remaining infinite tail to $A-rB$ is $-rk^{-|u|}$, so each such prefix guarantees $A-rB>0$ for every infinite extension. Conversely, if $A(y)-rB(y)>0$, its prefix differences converge to that positive value and $d(y[:m])=Qk^m(A(y[:m])-rB(y[:m]))>P$ eventually. Therefore $$\lambda>r\quad\Longleftrightarrow\quad E\cap C_r\ne\varnothing.$$ Emptiness is decidable. Enumerate the ultimately periodic members of $X$ as before, and use this upper-bound test on their rational candidate values. The periodic-maximizer theorem ensures termination. ◻
:::

#### Related work and scope.

The original result and rational comparison lemma apply to regular languages. Schaeffer's 2013 thesis [@schaeffer2013 Lemma 4.11 and Theorem 4.20] already uses infinite prefix limits for regular quotient sets and gives a polynomial-time optimization in that setting. The new argument uses repeated nonreturning ancestors in context-free derivations, not a finite-state cycle; it works for arbitrary ambiguous grammars. Targeted searches and a complete official Left to Solve solved export (83,825 records when checked) did not locate an exact prior extension. We assert neither a complexity bound for the context-free algorithm, nor the different limsup over distinct quotient values, nor an extension to morphic critical exponents. The second theorem uses canonical representations, not arbitrary redundant padding.

# AI Usage {#ai-usage .unnumbered}

The problem selection, proof discovery and note preparation were carried out by OpenAI Dot.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent root-agent review checked the primary question, the productive infinite derivation and pumping argument, discounted identity, effective language operations and the length-special analogue. No Lean formalization or human expert review is claimed.
