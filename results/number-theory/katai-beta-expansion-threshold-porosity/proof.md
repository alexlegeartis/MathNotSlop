# Porosity of coinciding threshold-dependent beta-expansions (2009)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 26 December 2026; revised 31 December 2026

## Abstract
We prove Kátai's 2009 conjecture: for distinct thresholds, the coincidence set of binary-digit $\beta$-expansions is Lebesgue null. It is uniformly porous, with explicit upper box dimension below one, including quasi-regular and mixed tie conventions. For each fixed base in $(1,2)$, almost every number separates all distinct thresholds simultaneously.

## Threshold expansions
Fix $1<q<2$ and let $\theta=q^{-1}$ and $L=(q-1)^{-1}$. In Section 7 of his 2009 paper, Imre Kátai ([Kátai (2009)](https://doi.org/10.5486/PMD.2009.4342)) considers digit expansions with an admissible threshold $\eta$ in
$$
 \theta\le\eta\le\frac{\theta^2}{1-\theta}=\theta L.
$$
For $x\in[0,L]$ define $R_0=x$, and recursively, for $j\ge0$, choose the digit $\epsilon_{j+1}\in\{0,1\}$ to be $0$ if $R_j<\eta$ and $1$ if $R_j>\eta$, and set $R_{j+1}=qR_j-\epsilon_{j+1}$. At equality use digit $1$ for the regular rule, digit $0$ for the quasi-regular rule. We allow either fixed convention separately at each threshold.

Kátai introduces these rules on $[0,q\eta)$ and $(0,q\eta]$, respectively (Eqs. (7.2)–(7.3), p. 158). The same rules define genuine expansions on the entire interval $[0,L]$ of his Conjecture 6: if the chosen digit is $0$, then $0\le qR_j\le q\eta\le L$; if it is $1$, then $0\le q\eta-1\le qR_j-1\le qL-1=L$. Induction therefore gives $R_j\in[0,L]$ for all $j$, including both endpoints. Unwinding the recursion yields
$$
 x=\sum_{k=1}^{n}\epsilon_k q^{-k}+q^{-n}R_n
 \quad\Longrightarrow\quad x=\sum_{k=1}^{\infty}\epsilon_k q^{-k}.
$$
For distinct admissible thresholds $a<b$ and fixed tie conventions, let $E(a,b)$ denote the set of numbers in $[0,L]$ with identical digit sequences at those two thresholds. The source asks whether this set has Lebesgue measure zero ([Kátai (2009)](https://doi.org/10.5486/PMD.2009.4342); Conjecture 6, p. 160); see the [original question](https://publi.math.unideb.hu/paper/1392/download/10_5486_PMD_2009_4342.pdf#page=12). 

## Porosity and dimension
**Theorem 1.** Let $a<b$ be admissible thresholds and let either tie convention be chosen independently at each level. Set
$$
 c=\min\left(\frac14,\frac{b-a}{2L}\right)>0.
$$
Every interval $J\subseteq[0,L]$ of positive length contains an open interval disjoint from $E(a,b)$ of length at least $c|J|$. Moreover, for every integer $m\ge1$ with $2^{-m}<c/3$,
$$
 \overline{\dim}_{B} E(a,b)\le\frac{\log(2^m-1)}{m\log2}<1.
 \tag{1}
$$
The set $E(a,b)$ has Lebesgue measure zero.

*Proof.*
Agreement forbids a whole interval of residual values, while common digit prefixes make residual differences expand by powers of $q$. We use either the first differing digits to find a hole, or the absence of such a difference to bound the diameter of all agreement points.

### The relative hole.
Write $E=E(a,b)$ and $\delta=b-a$. At every point of $E$ the two residuals agree, because the initial values and the chosen digits agree. If the common digit is $0$, then the residual is at most $a$; if it is $1$, then the residual is at least $b$. Thus no common residual can belong to $(a,b)$.

Fix an interval $J$ with endpoints $l<r$ in $[0,L]$, and put $\ell=r-l$ and $A=E\cap[l,r]$. Choose $N$ least with $q^N\ell\ge2L$, so $N\ge1$. Suppose first that there are two points of $A$ whose common digits differ at some index $j+1$ with $j<N$, and take the least such $j$. All points of $A$ have the same first $j$ digits. Hence for any $x,z\in A$ their residuals satisfy
$$
 R_j(z)-R_j(x)=q^j(z-x).
 \tag{2}
$$
Select $x,y\in A$ whose digits at index $j+1$ are $0$ and $1$, respectively. Then $R_j(x)\le a<b\le R_j(y)$, so, by (2),
$$
 x\le u<v\le y,\qquad
 u=x+\frac{a-R_j(x)}{q^j},\quad
 v=x+\frac{b-R_j(x)}{q^j}.
$$
If $z\in A\cap(u,v)$, (2) gives $a<R_j(z)<b$, a contradiction. Therefore $(u,v)$ lies in $J$, is disjoint from $E$ and has length
$$
 v-u=\frac{\delta}{q^j}>\frac{\delta\ell}{2L},
$$
where the strict inequality follows from the minimality of $N$.

If no such differing digit exists, all points of $A$ have the same first $N$ digits. Their residual differences after $N$ steps are thus $q^N$ times their initial differences. Since all residuals are in $[0,L]$, for nonempty $A$ we obtain
$$
 \sup A-\inf A\le Lq^{-N}\le\ell/2.
$$
The sum of the lengths of the gaps $(l,\inf A)$ and $(\sup A,r)$ is at least $\ell/2$. One of them consequently has length at least $\ell/4$ and misses $E$. If $A=\varnothing$, use $(l,r)$ itself. This proves the claimed relative hole for every $J$, with no closedness assumption on $E$ and independently of the tie choices.

### Covers at every scale.
Let $m\ge1$ be an integer with $2^{-m}<c/3$; such an $m$ exists since $c>0$. Put $B=2^m$ and subdivide any closed parent interval of width $w>0$ into $B$ closed children of width $h=w/B$. The open hole has width at least $cw>3h$. If its endpoints are $u,v$ and the left endpoint of the parent is $l$, take the child with left endpoint $l+kh$, where $k=\lfloor(u-l)/h\rfloor+1$. Its left endpoint is strictly larger than $u$ and at most $u+h$; its right endpoint is at most $u+2h<v$. Thus an entire closed child is omitted, including in the case of exact grid alignment.

Iterating from $[0,L]$ yields, for every integer $j\ge0$, a cover of $E$ by at most $(B-1)^j$ closed intervals of length $L/B^j$. The total length is at most $L((B-1)/B)^j$, which tends to zero, proving Lebesgue outer measure zero and hence Lebesgue nullity.

Let $N_E(\varepsilon)$ be the minimal number of closed intervals of length $\varepsilon$ needed to cover $E$. It is a positive integer because $0\in E$; a finite cover always exists. This is the usual covering number by sets of diameter at most $\varepsilon$, as any such set in the line lies in a closed interval of that length. For $0<\varepsilon<\min(1,L)$ choose $j$ least with $B^j\ge L/\varepsilon$. Then $B^j<BL/\varepsilon$. The preceding cover has intervals of width at most $\varepsilon$, which may be enlarged to width exactly $\varepsilon$. Writing $s=\log(B-1)/\log B$, we have
$$
 N_E(\varepsilon)\le(B-1)^j=(B^j)^s
 \le(BL)^s\varepsilon^{-s}.
$$
Since $0\le s<1$, taking the logarithmic upper limit gives
$$
 \limsup_{\varepsilon\downarrow0}
 \frac{\log N_E(\varepsilon)}{\log(1/\varepsilon)}\le s<1,
$$
which is (1), at all scales.
□

## Simultaneous separation
**Theorem 2.** For each fixed $q\in(1,2)$ there is a set of full Lebesgue measure in $[0,L]$ on which the expansions at every pair of distinct admissible thresholds, with arbitrary independent tie conventions, are distinct.

*Proof.*
Suppose an $x$ has identical expansions at thresholds $a<b$. For any threshold strictly between $a$ and $b$, its digits must agree with the outer digits at every step: the common residual is either at most $a$ and hence strictly below the intermediate threshold, or at least $b$ and hence strictly above it. This preserves equality of the residuals by induction and is independent of the intermediate tie convention.

Choose two distinct rational thresholds strictly between $a$ and $b$, with regular ties. They are admissible, and their expansions agree at $x$. Thus the set of $x$ allowing any pair of distinct thresholds (including mixed ties) with equal expansions is contained in the union of the regular agreement sets over all admissible rational pairs. That union is countable and is null by the first theorem. Its complement gives the required single full-measure set for the fixed base.
□

## Related work
Sidorov ([Sidorov (2003)](https://doi.org/10.2307/3647804)) proved that almost every number has a continuum of $\beta$-expansions. This implies nullity of the set of numbers with a unique unrestricted expansion, but does not state separation of every prescribed pair of threshold-dependent expansions. The threshold recursion with tolerance for choices in the intermediate band was used for beta-encoders by Daubechies, DeVore, Güntürk and Vaishampayan ([Daubechies–DeVore–Güntürk–Vaishampayan (2002)](https://doi.org/10.1109/ISCAS.2002.1011470)); the admissible band $[1/\beta,1/(\beta(\beta-1))]$ and cautious selection are explicit in Daubechies, Güntürk, Wang and Yılmaz ([Daubechies–Güntürk–Wang–Yılmaz (2010; 2008 preprint)](https://arxiv.org/abs/0809.1257v1); Section I, Eqs. (5)–(6) of the preprint). They study accurate reconstruction, not coincidence at fixed distinct thresholds. We use an expanding-interval hole argument and the standard subdivision estimate for porous sets on a line.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/28fbfceec078d5594770b4174a051c7e127c56c7/results/number-theory/katai-beta-expansion-threshold-porosity/lean) verifies both digit rules and the actual expansions on $[0,L]$, the exact porosity constant, cover counts and nullity, the conventional upper box dimension bound at all scales, and simultaneous separation. All claims are verified from Mathlib with no external theorem arguments.

## AI Usage
OpenAI Dot developed the proof, searched the related literature, prepared the exposition and formalized the revised argument in Lean.

## AI Reviewers
Separate OpenAI Dot reviewers checked the mathematics, source and formal statements, and freshly replayed all twelve Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/number-theory/katai-beta-expansion-threshold-porosity/note.pdf) tracked an enlarged survivor interval. We now use the first differing digits among actual agreement points and make the all-scale dimension estimate explicit, matching the Lean proof without changing the conclusions.

## References

- Ingrid Daubechies, Ronald DeVore, C. Sinan Güntürk and Vinay A. Vaishampayan. *Beta expansions: A new approach to digitally corrected A/D conversion*. Proceedings of the IEEE International Symposium on Circuits and Systems, volume 2, pp. II-784–II-787, 2002. [DOI](https://doi.org/10.1109/ISCAS.2002.1011470)
- Ingrid Daubechies, C. Sinan Güntürk, Yang Wang and Özgür Yılmaz. *The Golden Ratio Encoder*. IEEE Transactions on Information Theory, 56(10):5097–5110, 2010. [DOI](https://doi.org/10.1109/TIT.2010.2059750) · [arXiv:0809.1257v1](https://arxiv.org/abs/0809.1257v1)
- Imre Kátai. *Open problems originated in our research work with Zoltán Daróczy*. Publicationes Mathematicae Debrecen, 75(1–2):149–165, 2009. [DOI](https://doi.org/10.5486/PMD.2009.4342)
- Nikita Sidorov. *Almost every number has a continuum of β-expansions*. American Mathematical Monthly, 110(9):838–842, 2003. [DOI](https://doi.org/10.2307/3647804)
