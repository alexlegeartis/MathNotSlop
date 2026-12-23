A matching joins the $2n$ labelled vertices $0,1,\ldots,2n-1$, in clockwise order, in disjoint pairs. Deleting all but three chords and recording their labels in endpoint order gives a six-letter word, standardized by numbering the first occurrences $1,2,3$. Brackets denote the set of words obtained by rotating a pattern and standardizing again. Write $a_n,b_n$ for the numbers of matchings avoiding $[123321]$ and $[112233]$, respectively. We count *labelled matchings*; it is the forbidden pattern, not the matching, that is taken up to rotation. Put $a_0=b_0=1$.

Cervetti and Ferrari treated three of the five cyclic classes of order three. For the other two, they reported that they “did not succeed in finding a formula for the number of matchings avoiding the remaining two unlabeled patterns of order three” (Cervetti and Ferrari 2022, sec. 6). We give finite sums and recurrences, not algebraic generating functions. $$\begin{array}{c|rrrrrrrrr}
n&0&1&2&3&4&5&6&7&8\\\hline
a_n&1&1&3&12&53&240&1086&4872&21633\\
b_n&1&1&3&13&71&463&3495&29907&285697
\end{array}$$

# Avoiding a chord with a whole chord on each side

The rotations in $[123321]$ are $123321,122133,112332$. In each, one chord separates the other two: each component of the circle with its endpoints removed contains a whole chord. Conversely any such triple gives this pattern. Thus a matching avoids $[123321]$ precisely when one side of each chord contains no whole chord.

For $S=\{s_1<\cdots<s_n\}\subset\{0,\ldots,2n-1\}$, let $E=\{e_1<\cdots<e_n\}$ be its complement. Extend $s_{i+n}=s_i+2n$ and $e_{i+n}=e_i+2n$ to all integers, and put $F(t)=\max\{j:e_j\le t\}$. Define $\delta(s)=\mathbf1_{\{s<n\}}$ and $$L(S)=\max_i(F(s_i)+1-i),\qquad
 U(S)=\min_i(F(s_i+n-1+\delta(s_i))-i),$$ where the extrema use $1\le i\le n$. Write $\left[x\right]_+=\max(0,x)$.



**Theorem 1**. *For $n\ge1$, $$a_n=\sum_{|S|=n}\left[U(S)-L(S)+1\right]_+.$$*





*Proof.* A side containing no whole chord contains at most one endpoint from each of the $n-1$ other chords. Its clockwise length between its boundary endpoints is therefore at most $n$. If it is exactly $n$, every other chord has one endpoint on each side. Orient a chord along its shorter arc, breaking a diameter tie by starting in $[0,n)$. In an avoiding matching the chosen open arc contains no whole chord.

Let $S$ be the resulting starts. Lift the end of each arc to $(s_i,s_i+n]$, and extend the lifts periodically. The lifted ends increase strictly: an inversion would put both endpoints of the later arc inside the earlier one. Since the lifted arcs exhaust every end once, the end of the $i$th arc must be $e_{i+k}$ for a single integer $k$.

Conversely, an increasing matching $s_i\mapsto e_{i+k}$ whose spans are positive, at most $n$, and of length $n$ only at starts $s_i<n$ (in the first period) obeys the canonical orientation. No chosen open arc can contain another chord in start–end order, since that would invert the ends. Nor can it contain one in end–start order: if the gap from that end to its next start lies strictly inside an arc of length at most $n$, the span of the other chord is $2n$ minus this gap, strictly greater than $n$. Thus the matching avoids the pattern.

For fixed $S$, the span conditions amount to $s_i<e_{i+k}\le s_i+n-1+\delta(s_i)$ for every $i$. They give the integer interval $[L(S),U(S)]$. Each admissible shift gives one distinct matching, since each end lift of an oriented chord is unique. ◻



#### Polynomial recurrence.

Every contributing shift lies in $0\le k\le n$: at $s_1$, $F(s_1)\ge0$, and the upper cutoff at $s_n$ is less than $3n$, so $F$ there is at most $2n$. Fix $k$ and $A=|S\cap[0,n)|$. Read vertices $j$ and $j+n$ together for $0\le j<n$, choosing independently whether each is a start. Let $x_0$ be the number of starts seen in the first half before the step, and let $x,y$ be the numbers seen in the two halves after it. Use these tests whenever the indicated vertex is a start: $$\begin{aligned}
 j:\quad &j+2-2x\ \le k\le\ n+j+1-A-y-x ,\\
 j+n:\quad &n+j+2-2(A+y)\ \le k\le\ n+j-x_0-A-y .
\end{aligned}$$ Indeed $F(j)=j+1-x$, $F(j+n)=n+j+1-A-y$, and the upper cutoff for $j+n$ has $F(2n+j-1)=n+j-x_0$. Initialize the table at $(0,0)$ with count one. Add each old entry to the states reached by its admissible choices. Sum the final entry at $(A,n-A)$ over $A,k=0,\ldots,n$. This evaluates Theorem <a href="#th:a" data-reference-type="ref" data-reference="th:a">1</a> in $O(n^5)$ arithmetic operations with two $O(n^2)$ layers.

# Avoiding three disjoint intervals and their rotations

In endpoint order, $[112233]$ consists of $112233$ (three disjoint intervals) and $122331$ (one interval enclosing two disjoint intervals). If all left endpoints precede all right endpoints, every interval passes through the same gap and all $n!$ pairings avoid. Otherwise let $a$ be the first right endpoint and $c$ the last left endpoint, so $a<c$. Split into three consecutive blocks of vertices $$L=[0,a),\qquad M=[a,c],\qquad R=(c,2n).$$ A chord wholly in $M$ lies strictly between $a$ and $c$ and makes a disjoint triple with the chords ending at $a$ and starting at $c$. Conversely, the middle chord of a disjoint triple starts after $a$ and ends before $c$. Hence after forbidding $112233$, only $L$–$M$, $M$–$R$ and $L$–$R$ chords remain. Write their numbers as $u,v,w$, where $u,v\ge1$ and $u+v+w=n$. Call the $L$–$R$ chords *outer*.

For fixed $u,v,w$, the following three two-letter words, recording types rather than chord identities, describe the possible endpoint orders:

- $L$ interleaves $u$ starts of $L$–$M$ chords and $w$ outer starts;

- $M$ interleaves $u$ ends $B_1,\ldots,B_u$ and $v$ starts $C_1,\ldots,C_v$, with first letter $B$ and last letter $C$;

- $R$ interleaves $v$ ends $D_1,\ldots,D_v$ of $M$–$R$ chords and $w$ outer ends $E_1,\ldots,E_w$.

Indices are always in increasing order *within* the indicated type.

A disjoint pair must be an $L$–$M$ chord followed by an $M$–$R$ chord; only an outer chord can contain both. For an outer start $l$, take the earliest $B$ matched to an inner start later than $l$, and then the earliest $D$ matched to a $C$ later than this $B$. Call that $D$ the threshold $r(l)$, or take $r(l)=+\infty$ if either set is empty. An outer end $e$ forms a forbidden triple with start $l$ exactly when $e>r(l)$; equality is impossible since $D$ and $E$ are disjoint vertex types. The allowed ends form nested prefixes as $l$ increases. Thus for the ordered outer starts $l_1,\ldots,l_w$ the number of completions is $$\label{eq:P}
 P=\prod_{h=1}^w \left[\#\{e\in E:e<r(l_h)\}-h+1\right]_+.$$ At each step all previously used ends are in the current prefix.

#### Compressing the two inner permutations.

For a permutation $\pi$ of $1,\ldots,d$, let $p_i=\min_{i\le j\le d}\pi_j$ and $p_{d+1}=+\infty$. Its possible profiles are exactly the nondecreasing integer lists with $1\le p_i\le i$. The multiplicity of a profile is $$\label{eq:W}
 W(p)=\prod_{\{i:p_i=p_{i+1}\}}(i+1-p_i).$$ To verify this, fill from right to left. At a strict drop $\pi_i=p_i$ is forced. At a tie, the suffix has already used $d-i$ larger-or-equal values, including $p_i$, leaving $i+1-p_i$ values strictly larger than $p_i$. These factors are positive, so every stated profile occurs.



**Theorem 2**. *For each triple of interleavings above, sum over profiles $p,q$ of lengths $u,v$. For an outer start $l$, let $i$ be the index of the first $L$–$M$ start later than $l$, let $j$ be the index of the first $C$ later than $B_{p_i}$, and set $r(l)=D_{q_j}$, with the same infinity convention. Then $$b_n=n!+\sum_{\substack{u,v\ge1,\ w\ge0\\u+v+w=n}}\ 
       \sum_{\text{three interleavings}}\ \sum_{p,q} W(p)W(q)P .$$*





*Proof.* Take $p$ for the permutation matching the ordered inner starts in $L$ to $B$, and $q$ for the permutation matching $C$ to $D$. The two successive suffix minima are exactly the two endpoints used in the definition of $r(l)$. Hence <a href="#eq:P" data-reference-type="eqref" data-reference="eq:P">[eq:P]</a> counts the outer bijections independently of the rest of the two permutations. Equation <a href="#eq:W" data-reference-type="eqref" data-reference="eq:W">[eq:W]</a> accounts for those permutations. The split at $a,c$ is unique and the words and bijections reconstruct the matching. Thus each eligible matching occurs once. ◻



# A polynomial recurrence for the second count

Here is a recurrence for Theorem <a href="#th:b" data-reference-type="ref" data-reference="th:b">2</a> that never lists all profiles. Fix $u,v,w$ and define $$G(d,s)=\begin{cases}\binom{d+s-1}{s},&d>0,\\
 \mathbf1_{\{s=0\}},&d=0.\end{cases}$$ This counts extensions by $d$ markers and $s$ other letters up to the last new marker, starting right after the previous marker. Write $(t)_l$ for a falling factorial, with $(t)_0=1$ and $(t)_l=0$ if $l>0$ and $t<l$.

At the start of stage $i$, the next inner start in $L$ has rank $i$, $p=p_i$, and the prefix of $M$ through $B_p$ has $m$ starts of type $C$. Set $j=m+1$ and $Q=q_j$. The prefix of $R$ through $D_Q$ has $z$ outer ends, and $h$ outer starts have been assigned. Since $M$ ends in a $C$, one always has $m<v$. Initialize $$i=p=j=Q=1,\quad m=h=0,\quad z=0,\ldots,w$$ with weight one for each $z$: the first $M$ letter is $B_1$ and the $R$ prefix through $D_1$ consists of $z$ outer ends followed by $D_1$. Sum over the following choices, multiplying weights along a path.

1.  Before inner start $i$, place $l=0,\ldots,w-h$ outer starts. Their common threshold is $D_Q$. Multiply by $(z-h)_l$ and replace $h$ by $h+l$.

2.  If $i<u$, choose $p\le p'\le i+1$ and $m\le m'<v$. Multiply by $$G(p'-p,m'-m)\begin{cases}i+1-p,&p'=p,\\1,&p'>p.\end{cases}$$ The word $M$ has now been extended through $B_{p'}$. Advance the inner index from $j$ to $m'+1$ by the rule below. Continue at $i+1$ with $p',m'$.

3.  If $i=u$, complete $M$ with weight $\binom{u-p+v-m-1}{u-p}$ (the last letter is $C$). Advance the inner index to $j=v$ by the same rule, and finish with $$\binom{v-Q+w-z}{v-Q}\,(w-h)! .$$ The binomial completes the $R$ word. The remaining outer starts come after the last inner start in $L$, so any permutation of the remaining ends is allowed.

#### Inner advance.

For each unit advance $j\longmapsto j+1$ choose $Q\le Q'\le j+1$ and $z\le z'\le w$. Multiply by $$G(Q'-Q,z'-z)\begin{cases}j+1-Q,&Q'=Q,\\1,&Q'>Q,\end{cases}$$ and replace $j,Q,z$ by $j+1,Q',z'$. The profile factor comes from <a href="#eq:W" data-reference-type="eqref" data-reference="eq:W">[eq:W]</a>; the $G$ factor extends $R$ exactly through $D_{Q'}$. The ending sentinels in the profiles have no tie weight. Summing over fixed sizes and adding $n!$ gives $b_n$. This reading order generates each of the three words and both profiles once; its factors reproduce <a href="#eq:P" data-reference-type="eqref" data-reference="eq:P">[eq:P]</a> and <a href="#eq:W" data-reference-type="eqref" data-reference="eq:W">[eq:W]</a>.

For a concrete complexity bound, cache by the seven integers $(i,p,m,j,Q,z,h)$ and a phase: outer placement, profile extension, or inner advance. In the inner phase $m$ denotes the new target minus one. For the final advance use $i=u+1$ and target $v$. There are $O(n^7)$ states for fixed $u,v$, and at most $O(n^2)$ moves from a state. Precomputing binomial and falling factorial values gives $O(n^{11})$ arithmetic operations over all size pairs, and $O(n^7)$ working entries if pairs are treated consecutively. These are arithmetic counts, not bit-complexity or optimality claims.

#### Checks.

Direct enumeration through $n=7$ generated every perfect matching and independently examined the cyclic type of each chord triple. It agrees with both recurrences. The explicit suffix-profile sum also agrees through $n=8$. Beyond the table above, the first recurrence gives $a_9=95112$ and $a_{10}=414482$; the second gives $b_9=3011127$ and $b_{10}=34687505$.

#### AI Usage.

OpenAI Dot research agents developed the short-arc and three-block decompositions, derived the formulas and recurrences, and compared their implementations against exhaustive enumeration on small inputs.

#### AI Reviewers.

A second agent independently checked the short-arc orientation, the shift bijection and its converse. A separate review checked the two forbidden interval types, nested prefixes, suffix-profile multiplicities and all transitions and terminal factors in the second recurrence. No human or proof-assistant verification is claimed.





Cervetti, Matteo, and Luca Ferrari. 2022. “Enumeration of Some Classes of Pattern Avoiding Matchings, with a Glimpse into the Matching Pattern Poset.” *Annals of Combinatorics* 26: 971–95. <https://doi.org/10.1007/s00026-022-00596-1>.




