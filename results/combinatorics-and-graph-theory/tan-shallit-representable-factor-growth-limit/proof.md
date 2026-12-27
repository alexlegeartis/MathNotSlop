> For the family $R_n^\circ$ of nonempty subsets of $\{0,1\}^n$ realized as the length-$n$ factors of a circular word, Tan and Shallit ask: *Does the limit $\lim_{n\to\infty}|R_n^\circ|^{1/2^n}$ exist?* See [the 2013 preprint, §7, Problem 1](https://arxiv.org/pdf/1304.3666v1#page=12).
>
> [Primary source](https://arxiv.org/pdf/1304.3666v1#page=12).

# Statement

Let $R_n$ denote the analogous family for ordinary finite words. There is a computable constant $h$ such that $$\frac{\log_2|R_n^\circ|}{2^n}
 =h+O\left(\frac{\log^2 n}{n}\right),\qquad
 \frac{\log_2|R_n|}{2^n}
 =h+O\left(\frac{\log^2 n}{n}\right).$$ We also establish an exact finite-network variational formula and the bounds $$\label{eq:constants}
 7^{1/4}(1+4/49+2/2401)^{1/16}
 \ \le\ 2^h\ \le\ 27116272^{1/32}.$$ These improve the bounds $\sqrt2$ and $10^{1/4}$ of the source (Tan and Shallit 2013).

# A marker cut

Use the de Bruijn directed graph $G_m$ with $V=2^m$ vertices, namely the binary words of length $m$, and $2V$ edges, namely the binary words of length $m+1$. The edge $x_1\cdots x_{m+1}$ goes from $x_1\cdots x_m$ to $x_2\cdots x_{m+1}$. Ordinary and circularly representable nonempty sets are exactly supports of directed walks and of closed directed walks respectively. This follows by reading the successive overlapping factors, repeating a closed walk if necessary to obtain a sufficiently long circular witness.

Fix integers $\ell\ge2$ and $L\ge1$, with $m\ge8L+2\ell+10$. Use the marker $0^{\ell-1}1$; set $c=\lfloor m/2\rfloor$ and $a_\pm=c\pm L$. In a word $v$, define $a(v)$ to be the leftmost start position of the marker in $[a_-,a_+]$, if there is one. Retain the edge $v\to w$ exactly when both anchors exist and $a(w)=a(v)-1$. Write $H_m$ for the retained graph, $s$ for the number of deleted edges and $B$ for their endpoints; $b=|B|\le2s$.

When $a(v)>a_-$ exists, both outgoing edges are retained: the marker shifts left by one, and an earlier marker in the new window would imply an earlier one in the original window. All tests are in the central part of the word. Conversely both outgoing edges are deleted if $a(v)=a_-$ or no marker exists. For a uniform random word $v$ this gives $$\delta:=\frac{s}{2V}
 =\Pr(\text{no marker start in }[a_-,a_+])+2^{-\ell}.$$ It is independent of sufficiently large $m$ for fixed $\ell,L$. Choosing $\ell$ large and then $L$ large makes $\delta$ arbitrarily small. Every retained edge strictly decreases the anchor, so $H_m$ is acyclic.

# The finite components

A vertex without a marker is isolated. For other vertices write letter positions in coordinates relative to the anchor, so a word with anchor $a$ occupies $[1-a,m-a]$ and its marker starts at coordinate zero. Across a retained edge the overlapping coordinates agree. Every weak component therefore shares a string on $$J=[1-a_-,m-a_+].$$ This interval contains $[-2L,\ell-1]$. Fix such a component and its common string. Given any proposed anchor $a\in[a_-,a_+]$, the leftmost-marker condition is exactly that zero is a marker start and no marker starts at relative positions $a_--a,\ldots,-1$. It depends only on the common string on $J$. The admissible indices thus form an initial interval $[a_-,d]$. Put $k=d-a_-$, so $0\le k\le2L$. Adjacent anchored words now all agree on the larger common intersection $$J'=[1-a_-,m-d].$$ Fix the string on this interval. At anchor $a=a_-+j$, the possible words have arbitrary $j$-bit prefix and arbitrary $(k-j)$-bit suffix around that core. All have the prescribed anchor, since its tests use $J\subseteq J'$, and no two words at different stages have equal anchors.

The resulting vertices form exactly one weak component: at stage $j\ge1$ both outgoing edges discard the first prefix bit and append an arbitrary suffix bit, going to stage $j-1$. At stage zero none is retained. At stage $j<k$ both incoming edges are retained, since prepending either bit gives a valid anchor $a+1$ by the same core test. At stage $k$ neither is retained. There are no retained edges leaving this collection, and every top-stage prefix can be joined to every bottom-stage suffix by appending its bits in succession. This also proves weak connectivity. Denote the resulting $k$-stage butterfly by $H(k)$, with $(k+1)2^k$ vertices and $k2^{k+1}$ edges. Its boundary in $B$ is precisely its top and bottom stages, including the sole stage if $k=0$.

Let $Q_k$ be the number of edge subsets of $H(k)$ in which each selected edge lies on a selected top-to-bottom path; include the empty set, so $Q_0=1$. For a retained component $C$ denote this number by $Q(C)$, taking $Q(C)=1$ for an isolated no-anchor vertex. Equivalently, every selected edge must lie on a selected directed path between boundary vertices.

The normalized component sum $$l_{\ell,L}=\frac1{2V}\sum_C\log_2Q(C)
 =\frac12\,\mathbb E_v\frac{\log_2Q(C(v))}{|C(v)|}$$ is independent of sufficiently large $m$. In fact the type $k$ and the presence of an anchor depend only on the block of $v$ in positions $[c-3L,c+L+\ell-1]$: identify the anchor and test the possible earlier markers at relative positions at least $-2L$. This is a fixed-length uniform binary block. Both $|C(v)|$ and $Q(C(v))$ are determined by its type (and the isolated no-anchor contribution is zero). Thus $l_{\ell,L}$ is an explicitly computable finite sum.

# Counting closed supports

Let $F_m=|R_{m+1}^\circ|$. Any closed witness walk uses a deleted edge, since $H_m$ is acyclic. Split it cyclically at the traversals of deleted edges. Each intervening retained run is a boundary-to-boundary path in a component, counted by its local rule. Hence $$\log_2 F_m\le\sum_C\log_2Q(C)+s.$$

For the lower bound fix a connector set $T$: for every $v\in B$, include the canonical length-$m$ directed path $v\to 0^m$ appending zeros, and the canonical path $0^m\to v$ appending the bits of $v$. The set is nonempty, since the all-ones vertex has no anchor. At the $j$th stage of paths from the hub there are at most $\min(b,2^j)$ distinct edges, indexed by prefixes of length $j$ of $v$; for paths to the hub use suffixes and the reverse stage indexing. Therefore $$|T|\le 2\sum_{j=1}^m\min(b,2^j)
 \le 2b\bigl(\log_2(V/b)+3\bigr).$$ The last estimate is the geometric sum up to $\lfloor\log_2b\rfloor$ and a constant bound $b$ for each remaining stage.

Choose admissible subsets independently in each component and adjoin $T$. Every selected edge lies on a boundary-to-boundary path, and the connector paths from and to the hub close it into a walk through the hub. Every edge of $T$ similarly lies on a walk obtained by concatenating its own paired connector paths. Concatenating these finitely many walks realizes exactly the enlarged support as a circular factor set. Recovering the original choices from this enlarged support has multiplicity at most $2^{|T|}$, since they are determined outside $T$. It follows that $$\log_2 F_m\ge\sum_C\log_2Q(C)-|T|.$$ For $\delta<1/8$, using $b/V\le4\delta$ and monotonicity of $x(\log_2(1/x)+3)$ on $(0,1]$, the upper and lower bounds yield $$\label{eq:interval}
 l_{\ell,L}-4\delta\left(\log_2\frac1{4\delta}+3\right)
 \le \frac{\log_2 F_m}{2V}\le l_{\ell,L}+\delta.$$ The endpoints are independent of sufficiently large $m$. The quantity between them lies in $[0,1]$; the interval width tends to zero as the marker parameters make $\delta\to0$. This proves existence of its limit $h$, and also computability: the finite block frequencies, finite network counts and explicit error interval can be enumerated to any desired accuracy. Exponentiating gives the affirmative answer to Problem 1.

# Rate and ordinary words

The limit $h$ also lies in [\[eq:interval\]](#eq:interval){reference-type="eqref" reference="eq:interval"} for every fixed parameter pair, so that inequality bounds the error for each admissible $m$. For sufficiently large $m$ choose $L=\lfloor m/10\rfloor$ and $\ell=\lfloor\log_2(m/(1000\log_2m))\rfloor$; the preceding size restriction holds. Put $p=2^{-\ell}=\Theta(\log m/m)$. The marker has no nonempty proper border: its proper prefixes consist of zeros but every nonempty suffix ends in one. In a block with $t=\lceil1/p\rceil$ potential start positions, let $X$ count its occurrences. Its mean is $tp\ge1$. Overlapping occurrences are impossible and disjoint ones independent, so $\mathbb EX^2\le\mathbb EX+(\mathbb EX)^2$. Cauchy--Schwarz gives $\Pr(X>0)\ge1/2$. Fit $\lfloor(2L+\ell)/(t+\ell-1)\rfloor$ such independent blocks in the marker window. Because $t+\ell-1\le2/p$ eventually, their number is at least $Lp-1\ge50\log_2m$ for large $m$. The no-marker probability is therefore $O(m^{-50})$. We obtain $\delta=O(\log m/m)$ and the asserted $O(\log^2m/m)$ error from [\[eq:interval\]](#eq:interval){reference-type="eqref" reference="eq:interval"}.

For ordinary words, every circular support is realizable by an ordinary witness. Conversely, take a walk witnessing an ordinary support, with endpoints $u,v$, and adjoin the canonical length-$m$ path $v\to u$ by appending the bits of $u$. Its support is circular. Given the enlarged support, the two ordered endpoints, and the membership of the edges of that added path in the original support, the original support is determined. There are at most $V^2\,2^m$ such auxiliary choices. Thus $$F_m\le |R_{m+1}|\le 2^{3m}F_m.$$ After dividing logarithms by $2^{m+1}$ the error is negligible. This proves the ordinary-word assertion.

# A variational formula

Put $q_k=2^{-k}\log_2Q_k$. Splitting $H(k)$ at intermediate stage $j$ decomposes its upper segment into $2^j$ copies of $H(k-j)$ and its lower segment into $2^{k-j}$ copies of $H(j)$. They are distinguished by bits not changing in the corresponding segment. The copies partition the edges; each restriction of an admissible support is admissible, by restricting any selected top-to-bottom path. Hence $$Q_k\le Q_{k-j}^{2^j} Q_j^{2^{k-j}},
 \qquad q_k\le q_{k-j}+q_j.$$ By subadditivity $\lambda=\lim_{k\to\infty}q_k/k=\inf_{k\ge1}q_k/k$ exists, and $0\le q_k/k\le2$. Consider marker parameter pairs with $\delta\to0$. For fixed $M$, components of index $k\le M$, including no-anchor isolates, occupy at most $(M+1)b/V\le4(M+1)\delta$ of the vertices, because their boundary fraction is at least $1/(M+1)$. Thus the component index diverges in probability under the uniform vertex law. The bounded component expectation defining $l_{\ell,L}$ consequently tends to $\lambda/2$, and the interval bound forces $h=\lambda/2$. In particular, $$\boxed{\displaystyle
 h=\frac12\inf_{k\ge1}\frac{\log_2Q_k}{k2^k}.}$$

# Explicit improved bounds

Each transition in $H(k)$ is the disjoint union of $2^{k-1}$ directed $K_{2,2}$ blocks, corresponding to the bits stable in that shift. There are seven subsets of one such block with all rows and columns nonempty. If every vertex is active, choosing any of these independently gives admissible supports, since every selected edge can extend to a full path. In particular $Q_k\ge 7^{k2^{k-1}}$.

For a stronger lower bound take $k$ even and keep every even-stage vertex active. At each odd stage, the block pairings from the preceding and following transitions vary two different bits (last suffix bit and first prefix bit) and form disjoint four-cycles, $2^{k-2}$ per odd stage. In each four-cycle allow no inactive vertex, one of its four singleton choices, or one of its two diagonals. Neither pairing then has two inactive vertices. If one endpoint of a middle-stage pair is inactive, its incident $K_{2,2}$ block has only one admissible choice (both edges incident to the active endpoint), rather than seven. An inactive singleton affects two blocks, while a diagonal affects four distinct blocks, so the weighted factor per square is $W=1+4/49+2/2401$. All squares and odd stages have disjoint block choices, and the supports determine their inactive vertices. Every selected edge lies on a full path because each active internal vertex has positive in- and out-degree. There are $k2^{k-3}$ squares, giving $$Q_k\ge 7^{k2^{k-1}}W^{k2^{k-3}},$$ which proves the lower bound in [\[eq:constants\]](#eq:constants){reference-type="eqref" reference="eq:constants"} by the limiting formula.

For an upper bound define the number $f(a,b)$ of edge subsets in one block with $a$ active rows and $b$ active columns, all active degrees positive and no inactive edges. It is $1$ at $(0,0)$ and when both arguments are positive and one equals one, $7$ at $(2,2)$, and zero otherwise. At the top and bottom boundary transitions each active endpoint on the internal stage has three choices independently. Thus $Q_2=10^4$, recovering the source's upper bound. For $H(4)$ fix the active middle-stage vertices. Summing over the adjacent internal active sets, including the first and last transition weights, gives the contribution $$g(b)=\sum_{a=0}^2\binom2a f(a,b)3^a,\qquad
 (g(0),g(1),g(2))=(1,15,69)$$ for a pair with $b$ active vertices. The two pairings of the middle-stage vertices form four independent squares. For each square sum over its sixteen binary active matrices $D$, weighting by the product of $g$ on the two row sums and the two column sums. The contribution is $$A=1+4\cdot15^2+4\cdot69\cdot15^2+
 2\cdot15^4+4(69\cdot15)^2+69^4=27116272.$$ Then $Q_4=A^4$. The variational formula gives $h\le(\log_2A)/32$, the upper bound in [\[eq:constants\]](#eq:constants){reference-type="eqref" reference="eq:constants"}.

# Related Work

The result concerns the full limit-existence question. It does not evaluate the exact numerical constant or address the two other open questions on shortest representations and factor-set collisions in (Tan and Shallit 2013). The relationship of de Bruijn graphs to lamplighter graphs was studied in (Grigorchuk, Leemann, and Nagnibeda 2016); the proof here uses an explicit anchored decomposition and the entropy cost of its connector paths.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the marker cut, butterfly decomposition, local-to-global counting bounds, variational formula, and explicit constants. It also checked the exact primary question and searched for earlier solutions; finite component and arithmetic checks were used as corroboration, not as the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot mathematical review checked the source definition and Problem 1, the marker component classification, connector multiplicity, rate, variational formula, and improved numerical constants. The argument is not formally verified or human peer reviewed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-gln2015 .csl-entry}
Grigorchuk, Rostislav, Paul-Henry Leemann, and Tatiana Nagnibeda. 2016. "[Lamplighter groups, de Bruijn graphs, spider-web graphs and their spectra]{.nocase}." *Journal of Physics A: Mathematical and Theoretical* 49 (20): 205004. <https://doi.org/10.1088/1751-8113/49/20/205004>.
:::

::: {#ref-tanshallit2013 .csl-entry}
Tan, Shuo, and Jeffrey Shallit. 2013. "[Sets Represented as the Length-$n$ Factors of a Word]{.nocase}." In *Combinatorics on Words*, 8079:250--61. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-642-40579-2_26>.
:::
:::
