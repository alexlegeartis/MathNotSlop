#### Original questions.

Schaeffer's 2013 thesis [@schaeffer2013 §6.3, pp. 112--113] conjectures, before its numbered questions, that the supremum, infimum and extremal special points of a set of rationals recognized in Fibonacci numeration are computable. The narrower numbered Question 6.4 asks for a specific line-digraph linear-fractional program. Mousavi, Schaeffer and Shallit [@mss2016 §3.10] explicitly ask about computability of critical exponents of Fibonacci-automatic words (and more generally Pisot-automatic words). Baranwal [@baranwal2020 §5.1.2, Theorem 5.2] proves the relevant identification of special points with a real-base approximation and states that the largest special point is computable in the Fibonacci case, but leaves the critical exponent open. We answer the exact Fibonacci case, not all morphic or Pisot numeration systems.

#### Notation.

Let $\phi=(1+\sqrt5)/2$, $\psi=1-\phi=-\phi^{-1}$, $F_0=0,F_1=1$, and $F_i$ the Fibonacci numbers. A digit string $d_1\cdots d_n$ has Fibonacci value $\sum_{i=1}^n d_i F_{n+2-i}$. Canonical individual Zeckendorf strings have digits $0,1$ and no consecutive ones. Encode pairs by padding the shorter string with zeros on the left and reading synchronously, with no simultaneous leading zero pairs. For a language $L$ of such pairs with positive denominator, write $q_F(w)$ for the quotient of their represented integers. Allowing extra simultaneous leading zero padding for the ordinary supremum makes no difference, since a finite-state transduction removes it.

::: theorem
**Theorem 1**. *For every nonempty effectively given regular language of Fibonacci digit pairs encoding positive denominators, the true supremum of $q_F$ belongs to $\mathbb Q(\phi)\cup\{+\infty\}$ and is exactly computable. The same holds for the infimum, and for the extended-real length-limsup and length-liminf when the language of canonical pairs is infinite.*
:::

#### Infinity and the known special-point step.

A canonical paired language has unbounded quotient set exactly when the initial zero runs of its second projection have unbounded lengths. Indeed, if a pair word of length $n$ has $m\ge1$ leading denominator zeros, its numerator has leading digit 1, hence numerator at least $F_{n+1}$, denominator at most $\sum_{i=2}^{n+1-m}F_i$; their ratio is bounded below by a positive constant times $\phi^m$. Conversely bounded $m$ gives a denominator at least $F_{n+1-m}$, so all quotients are bounded. The zero-prefix condition is decidable by the infinitude test on the intersection of the prefix closure with $(\{0,1\}\times\{0\})^*$. The unbounded case also gives infinite length-limsup. A finite language can be enumerated directly.

Suppose $L$ is infinite with bounded quotients. Let $X$ be its infinite prefix closure: every prefix of $x\in X$ extends to a word of $L$. On infinite $x$, write $$A(x)=\sum_{i\ge1} a_i\phi^{-i},\qquad
 B(x)=\sum_{i\ge1} b_i\phi^{-i}.$$ There is a uniform lower bound on $B$ in $X$. Binet's formula gives for any projection of a length-$n$ word $$[d_1\cdots d_n]_F
 =\frac{\phi^{n+2}}{\sqrt5}\sum_{i=1}^n d_i\phi^{-i}
 -\frac{1}{\sqrt5}\sum_{i=1}^n d_i\psi^{n+2-i}.$$ The final sum has absolute value at most $1/\sqrt5$ including its prefactor, since $\sum_{h\ge2}|\psi|^h=1$. Together with the uniform denominator bound and diagonal compactness, this proves Baranwal's special-point identification for the largest point: $$\lambda:=\lim_{N\to\infty}\sup\{q_F(w):w\in L,\ |w|\ge N\}
   =\max_{x\in X} A(x)/B(x).$$ The maximum is attained because $X$ is compact and the fractional map is continuous. Every point of $X$ is approached by finite extensions with lengths tending to infinity, and every maximizing long-word sequence has a prefix-limit point.

For completeness, a finite exact algorithm for this known $\lambda$ follows from the live-state DFA. Along a maximizing infinite run some state repeats in its first $|Q|+1$ visited states. Write $x=uvz$ with $v\ne\epsilon$, $|uv|\le |Q|$, and $v$ looping at the state after $u$. Every word $x_j=uv^jz$ lies in $X$. Put $D(y)=A(y)-\lambda B(y)$. Then $D(x_j)\le0$, $D(x_1)=0$, and $$D(x_{j+1})-D(x_j)
 =\phi^{-|u|-j|v|}\bigl(D(v)-(1-\phi^{-|v|})D(z)\bigr).$$ The constant sign of these differences forces them all to vanish. Hence $uv^\infty$ is another maximizer. Its projected fractions are geometric series in $\mathbb Q(\phi)$. Enumerating all such live prefixes and loops of length at most $|Q|$ gives $\lambda$ exactly. This part does not compute a possible finite quotient strictly above $\lambda$.

#### Algebraic thresholds for actual integer quotients.

We use the standard Fibonacci automata for addition and order from [@mss2016], and the classical synchronized Beatty map $t\mapsto\lfloor\phi t\rfloor$ (for example [@shallit2025]). Here is a direct proof of synchronization. For $t>0$ write $t=\sum_i d_iF_i$, with smallest selected index $h\ge2$. The shift $S(t)=\sum_i d_i F_{i+1}$ is obtained by appending a zero to its Zeckendorf word. By Binet, $$S(t)-\phi t=\sum_i d_i\psi^i.$$ Its absolute value is strictly less than 1. Its sign is $(-1)^h$: the next index $h+1$ is unselected and the absolute sum of all remaining terms is strictly less than $\sum_{i\ge h+2}|\psi|^i=|\psi|^h$. Thus $\lfloor\phi t\rfloor=S(t)-1$ if $h$ is even and $S(t)$ if $h$ is odd, and it is 0 at $t=0$. The one-position synchronized shift relation, parity of the number of trailing zero digits, and Fibonacci addition are all regular relations.

Now fix $r=(c+d\phi)/e\in\mathbb Q(\phi)$, $c,d,e\in\mathbb Z$, $e>0$. For a pair $(a,b)$ with $b>0$, set $U=ea-cb\in\mathbb Z$. Then $$\frac ab>r\ \Longleftrightarrow\
 \begin{cases}
 U\ge\lfloor\phi(db)\rfloor+1,&d>0,\\
 U\ge-\lfloor\phi((-d)b)\rfloor,&d<0,\\
 U>0,&d=0.
 \end{cases}$$ The two irrational cases use nonintegrality of $\phi |d|b$. Multiplication by a fixed nonnegative integer, addition, and order are synchronized by the addition automaton; signed terms can be moved between sides. The Beatty graph construction and projection over intermediate integers therefore make this threshold language regular. Non-strict comparisons are obtained in the same way (irrational thresholds cannot equal an integer quotient). In particular it is decidable whether $L$ contains a true quotient exceeding the exact algebraic $\lambda$.

#### True supremum.

If that test gives no, the supremum is $\lambda$. Otherwise choose any word in the nonempty intersection, whose rational quotient is $r>\lambda$. Then $L\cap\{q_F\ge r\}$ is finite: an infinite set of distinct canonical words would have unbounded lengths, forcing the length-limsup at least $r$. Enumerate this finite language exactly and take its largest quotient. All words outside it have quotient less than $r$, so this is the true supremum. There is no convergence-rate assumption. Together with the known $\lambda$ calculation and the infinity test this completes the algorithm. The infimum follows by swapping the projections and taking the reciprocal (zero numerators are tested separately, and the reciprocal of infinity is zero). For canonical infinite $L$, the length-liminf follows by the same reciprocal operation after testing whether there are infinitely many zero numerators. If there are only finitely many, discard them. Here an infinite length extremum is understood in the extended-real sense, not as a largest finite special point.

::: theorem
**Theorem 2**. *The critical exponent of every Fibonacci-automatic infinite word is exactly computable and belongs to $\mathbb Q(\phi)\cup\{+\infty\}$.*
:::

::: proof
*Proof.* The standard first-order automata construction of [@mss2016] recognizes the pairs $n\ge p\ge1$ such that some length-$n$ factor has period $p$: use $$\exists i\ \forall j\ (0\le j<n-p\ \Rightarrow\ w_{i+j}=w_{i+j+p}).$$ All indexing, addition and order relations are Fibonacci-recognizable. The supremum of their quotients $n/p$ is the critical exponent: the least period is included for each factor, and larger periods cannot increase its exponent. Apply the preceding theorem. Restricting $i=0$ also computes the initial critical exponent. ◻
:::

#### Context-free strengthening.

The conclusion on the quotient extrema also holds for effectively given context-free languages of valid Fibonacci representations. The infinity test, Binet limit identification, algebraic threshold test and finite-above-$\lambda$ reduction apply unchanged using closure under regular intersection, effective emptiness and infinitude. For finite context-free languages, enumeration is effective by repeatedly testing emptiness after deleting the finite list already collected. We only need replace the DFA calculation of $\lambda$.

Take a productive Greibach normal form grammar (each leftmost step emits a terminal). The finitely branching tree of partial derivations emitting prefixes of a maximizing $x\in X$ has arbitrary depth, hence an infinite path. Along the infinite nonreturning ancestral spine obtained by always following the first child whose expansion never finishes, a variable $C$ repeats. Between its occurrences a nonempty block $v$ is emitted and a variable stack suffix is left behind: $C\Rightarrow^* vC\beta$. If $u$ is the earlier terminal prefix and $z$ is the infinite continuation from the repeated $C$, that continuation never uses the old stack suffix. Thus all $uv^jz$ are genuine infinite derivation outputs in $X$; every prefix can be completed because all variables are productive. The same discounted difference identity forces $uv^\infty$ to maximize $\lambda$. This is the nonreturning-spine argument, not a finite-state cycle.

Enumerate all ultimately periodic $uv^\infty\in X$ by testing infinitude of $\operatorname{Pref}(L)\cap uv^*$. Their quotient candidates are in $\mathbb Q(\phi)$; one attains $\lambda$. To certify an upper bound, let $E$ consist of finite prefixes that admit arbitrarily long extensions in $L$; equivalently $E=\operatorname{Pref}(X)$. It is effectively context-free: after reading $u$ by Greibach steps, only finitely many residual variable stacks are possible. Arbitrarily long completions of one stack exist exactly when it contains a variable generating an infinite language. Precompute those variables by infinitude testing; a pushdown automaton can test their presence in the residual stack.

For $r\in\mathbb Q(\phi)$, $r\ge0$, let $C_r$ consist of prefixes satisfying $$\sum_{i=1}^{|u|}(a_i-rb_i)\phi^{|u|-i}>r/(\phi-1).$$ This language is regular. Choose $c\in\mathbb N_{>0}$ clearing the denominators of $r$ in $\mathbb Z[\phi]$. Multiply the expression on the left by $c$; maintain $d\in\mathbb Z[\phi]$ updated by $d\mapsto\phi d+c(a-rb)$. The conjugate coordinate evolves by multiplication by $\psi$ with bounded input, and so is uniformly bounded. Choose a real $T>\max(c(1+r)/(\phi-1),cr/(\phi-1))$. Once $d>T$ or $d<-T$ it remains on the same side; use absorbing states. Otherwise both algebraic coordinates are bounded, with only finitely many lattice possibilities in $\mathbb Z[\phi]$. These are effectively enumerable with exact arithmetic and comparison. Accept if $d>cr/(\phi-1)$. Thus $C_r$ is regular.

The minimal possible tail difference $A-rB$ after prefix $u$ is at least $-r\phi^{-|u|}/(\phi-1)$, so every infinite continuation of a prefix in $C_r$ has quotient greater than $r$. Conversely positive difference of some infinite $x$ is eventually certified by one of its prefixes. Consequently $\lambda>r$ iff $E\cap C_r\ne\varnothing$, an effective emptiness test. Enumerate the periodic candidates and halt at the first passing the upper-bound test. This computes $\lambda$ for context-free languages, completing the strengthening, including canonical length-special extrema. No untrimmed length-special claim is made.

#### The proposed rational linear-fractional program.

The specific rational-data recurrence-based program suggested in [@schaeffer2013 §6.3] cannot always return the true supremum as its literal finite optimum. For example the Fibonacci-automatic set $\{(F_{2m+2},F_{2m+1}):m\ge1\}$ is recognized by the paired single-1 patterns with the specified parity of zeros. Its quotients approach $\phi$ from below by Binet, so its supremum is irrational. A bounded optimum of a finite rational-data linear-fractional program with positive denominator is rational, by its standard linear programming transformation. This observation concerns rational-data formulations returning the literal optimum, not programs involving algebraic coefficients or further nonlinear processing.

#### Related work and scope.

The regular special-point result in Fibonacci numeration is explicitly credited to Baranwal. The exact integer comparison uses already known Fibonacci synchronization tools and leads to the new recovery of the true supremum and critical exponent. The context-free strengthening uses the nonreturning derivation principle. Targeted primary searches and a full Left to Solve solved export (83,854 rows at checking time) did not locate an exact prior true-supremum or critical-exponent extension. No complexity bound, claim about all Pisot numeration, or limsup over distinct rational quotient values is asserted.

# AI Usage {#ai-usage .unnumbered}

The problem search, proof generation and preparation of this note were carried out by OpenAI Dot.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent root-agent review verified the original sources, the normalized Binet estimate, shifted Zeckendorf comparator, finite-above-special reduction, and the context-free derivation and finite-state conjugate argument. No Lean formalization or human expert review is claimed.
