# Original conjectures

The upper $m$-shade of a family $\mathcal F$ on $[n]$ is $\nabla_m\mathcal F=\{U\in\binom{[n]}m:
A\subseteq U\text{ for some }A\in\mathcal F\}$. Let $M_0(n,m,k,t)$ maximize its size over $t$-intersecting $k$-uniform families. Let $N_0(n,m_k,m_l,k,l,t)$ maximize the product of the two shade sizes over cross-$t$-intersecting $k$- and $l$-uniform families, and let $N_1(n,m,k,t)=N_0(n,m,m,k,k,t)$. Cross-intersection means that a member of either family meets every member of the other in at least $t$ points.

In (Hirschorn 2008, Conjectures 1 and 5), Hirschorn proposed that the finite maxima come from the families $$\mathcal G_{ij}(n,s,t)=
 \{U\in\textstyle\binom{[n]}s:|U\cap[t+i+j]|\ge t+i\}.$$ The first formula maximizes $|\mathcal G_{ii}(n,m,t)|$ for $i\le k-t$ and $t+2i\le n$; the second maximizes $|\mathcal G_{ij}(n,m_k,t)|\,|\mathcal G_{ji}(n,m_l,t)|$ for $i\le k-t,\ j\le l-t,\ t+i+j\le n$, with nonnegative indices. Conjectures 2 and 6 instead ask whether $$\frac{M_0(2m,m,k,t)}{\binom{2m}{m}},\qquad
  \frac{\sqrt{N_1(2m,m,k,t)}}{\binom{2m}{m}}$$ vanish if $k=o(m),\ k\to\infty$, and $t/\sqrt{k}\to\infty$.

# Both finite formulas fail

Take $n=7,\ k=l=3,\ m=m_k=m_l=4,\ t=1$. The seven lines of the Fano plane each lie in four 4-sets; no 4-set can contain two lines, since their union has size five. Thus the shade has size 28. The three diagonal template sizes are $20,22,25$. For the cross templates the products, indexed by $0,1,2$, are $$\begin{pmatrix}
 400&300&136\\300&484&403\\136&403&625
 \end{pmatrix},$$ by choosing the required number of points of $[1+i+j]$. The Fano family paired with itself gives $28^2>625$.

In fact these counterexamples work for all $n\ge7$ and $n/2<m\le n-3$ with the same generating ranks and $t=1$. On the first seven coordinates, the Fano upward closure and the three diagonal families have the following rank counts: $$\begin{array}{c|rrrrrrrr}
  \text{rank}&0&1&2&3&4&5&6&7\\ \hline
  \text{Fano}&0&0&0&7&28&21&7&1\\
  \mathcal G_{00}&0&1&6&15&20&15&6&1\\
  \mathcal G_{11}&0&0&3&13&22&18&7&1\\
  \mathcal G_{22}&0&0&0&10&25&21&7&1
\end{array}$$ At ranks at least five the Fano count is full: the two possible excluded points meet at most five of the seven lines. Against each diagonal row the differences in ranks $r,7-r$, $0\le r\le3$, are $(-c_r,c_r)$ with $c_r\ge0$, $c_3>0$. After adding $n-7$ free coordinates, each pair contributes $$c_r\left[\binom{n-7}{m-7+r}-\binom{n-7}{m-r}\right]\ge0$$ by binomial symmetry and unimodality; outside indices give zero. At $r=3$ the first index lies in range, the second is one greater, and their sum exceeds $n-7$; hence this term is strictly positive.

For the cross claim let $X_h$ count the points of $[h]$ in a uniform $m$-set. The tails $q_j=\mathbb P(X_h\ge j)$ are log-concave in $j$: the positive mass ratios decrease, so $q_j/\mathbb P(X_h=j)$, a sum of products of these ratios, decreases on the support. Thus $q_{j+1}/q_j$ decreases there, and the same log-concavity holds at the boundary. If $i+j$ is even, apply it at $h=1+i+j$ to bound $q_{1+i}q_{1+j}$ by the square of the middle tail, a diagonal template. If $i+j$ is odd, the two indices are adjacent. Write $h=2r$, so the two thresholds are $r,r+1$. Conditional on $X_h=r$, the $h$-th point is present with probability $1/2$, and therefore $$\mathbb P(X_{h-1}\ge r)=\tfrac12(q_r+q_{r+1})
         \ge \sqrt{q_rq_{r+1}}.$$ Again the left side is a diagonal template. This proves both strict comparisons.

# The non-shade product formula also fails

Conjecture 4 of (Hirschorn 2008) proposes the same cross templates for the product of the original family sizes: $$\max_{i+j\le n-t}
   |\mathcal G_{ij}(n,k,t)|\,|\mathcal G_{ji}(n,l,t)|.$$ It also proposes that every maximizing pair has that form. Take $n=13,\ k=4,\ l=8,\ t=1$, so $n>k+l$. Let $\mathcal A$ consist of the complements in $[13]$ of the 9-sets in $$\mathcal C=\binom{[12]}9\ \cup\
             \{\{13\}\cup D:D\in\textstyle\binom{[10]}8\}.$$ Take $\mathcal B$ to be the 8-sets lying in none of the members of $\mathcal C$. Then $\mathcal A,\mathcal B$ cross-intersect by construction. The size of $\mathcal A$ is $220+45=265$. The excluded 8-sets are all 8-sets in $[12]$ and those containing 13 whose other seven points lie in $[10]$, giving $|\mathcal B|=1287-495-120=672$.

A nonzero template has $0\le i\le3,\ 0\le j\le7$. For $h=1+i+j$ its factors are the binomial sums $$\sum_{r\ge1+i}\binom hr\binom{13-h}{4-r},\qquad
 \sum_{r\ge1+j}\binom hr\binom{13-h}{8-r}.$$ The product table, in order of $i,j$, is $$\begin{pmatrix}
174240&177870&127260&74214\\
61710&127890&159390&148190\\
12420&41958&82110&117180\\
1278&6230&17640&36960
\end{pmatrix}
\quad(j=0,1,2,3),$$ $$\begin{pmatrix}
36120&14280&4200&710\\
108570&62160&25830&6102\\
130095&112350&70686&25650\\
61670&82782&85050&54450
\end{pmatrix}
\quad(j=4,5,6,7).$$ Thus every template is strictly below $265\cdot672=178080$. The comparison is at $n>k+l$, beyond the classical boundary $n=k+l$ where disjointness is just complementation. It does not contradict results restricted to $n\ge2\max(k,l)$.

# Both vanishing conjectures hold

Write $L=2k-t$ and $$I(v)=\tfrac12\big[(1+v)\log(1+v)+(1-v)\log(1-v)\big]
       \quad (0\le v\le1)$$ with its continuous endpoint convention. For all $L\le m$, with an absolute constant $C$, $$\mathbb P(S_L\ge t)
 \ \le\ \frac{M_0(2m,m,k,t)}{\binom{2m}{m}}
 \ \le\ \frac{\sqrt{N_1(2m,m,k,t)}}{\binom{2m}{m}}
 \ \le\ C \exp\{-LI(t/L)\},                                 \tag{1}$$ where $S_j=2|U\cap[j]|-j$ for a uniform $m$-subset $U$ of $[2m]$.

#### A short common prefix.

Apply the same left shift to both generating families. Cross-intersection is preserved: if exactly one member was moved from $j$ to $i<j$ and the overlap shrank, the other had $j$ but not $i$ and was kept only because its swapped version existed. That swapped member and the first original one already had the small overlap. Two simultaneously moved members preserve their overlap.

Also $\nabla_m(S\mathcal F)\subseteq S(\nabla_m\mathcal F)$ for such a shift. A shade set containing both or neither of the shifted points keeps an original witness. A set containing $i$ only either has an original witness itself or its $j$-version does. A set containing $j$ only has a witness avoiding $j$, or a witness kept only because its swap existed. In either case both versions of the shade set belonged to the original shade. Hence shifting weakly increases both shade sizes. Iteration terminates by the sum of all labels in the families.

For any pair $A,B$ in the two shifted $k$-families, the classical pair-prefix lemma (Frankl et al. 2014, Lemma 2.11(i)) gives $j$ with $|A\cap[j]|+|B\cap[j]|\ge j+t$. In particular $j\le L$. A direct verification is to write $b_i$ for the ordered elements of $B$ and choose successive distinct points at most $b_i$, taking an unused point outside $A$ if possible. The number of choices in $A$ after the last stage is $\max_i (i-|[b_i]\setminus A|)_+$, since each forced choice exhausts all outside points there. The new set lies in the shifted family, so this maximum is at least $t$. This gives the stated prefix.

Consequently any members $U,V$ of the two shades have $S_j(U)+S_j(V)\ge2t$ at some $j\le L$. The minima $a,b$ of $\max_{0\le j\le L}S_j$ on the two nonempty shades therefore satisfy $a+b\ge2t$.

#### Upper bound.

For a simple symmetric walk $W$, $S$ has its law conditioned on $W_{2m}=0$. On the first $L$ steps the density ratio at $W_L=s$ is $$\frac{\mathbb P(W_{2m-L}=-s)}{\mathbb P(W_{2m}=0)}
 \le C$$ by central binomial estimates and $L\le m$. Doob’s maximal inequality for $e^{\theta W_j}$ gives $$\mathbb P\!\left(\max_{0\le j\le L}W_j\ge h\right)
 \le \inf_{\theta\ge0}e^{-\theta h}(\cosh\theta)^L
 =e^{-LI(h/L)},\qquad 0\le h\le L.$$ Using $a,b$ and convexity and monotonicity of $I$ proves the right-hand side of (1). Empty families are harmless, and the middle inequality follows by taking the same family twice.

#### Lower bound and logarithmic rate.

Hirschorn’s diagonal template on $[L]$ is all $k$-sets in $[L]$. It is $t$-intersecting and its shade is exactly $S_L\ge t$, proving the lower bound in (1). For $L=o(m)$, Stirling’s estimates on the parity lattice give the point bounds $$\mathbb P(W_L=s)\ge cL^{-1/2}e^{-LI(|s|/L)},\qquad
 \frac{\mathbb P(W_{2m-L}=-s)}{\mathbb P(W_{2m}=0)}
       \ge c e^{-C s^2/m}\quad (|s|\le L).$$ The first holds also at the extremes; the second uses $I(v)=O(v^2)$ near zero. For $t\le L/2$, sum over same-parity $s\in[t,t+\sqrt L]$. There are order $\sqrt L$ such terms, and $I'(v)=\operatorname{arctanh}v$ bounds the exponent increment by $O(t/\sqrt L+1)$. The resulting logarithmic error in the lower bound relative to $-LI(t/L)$ is $O(1+t/\sqrt L+(t^2+L)/m)$. If $t>L/2$, the single term $s=t$ gives error $O(\log L+t^2/m)$; its parity is correct since $L=2k-t$.

When $k=o(m),\ k\to\infty$, both densities in (1) tend to zero if and only if $t/\sqrt k\to\infty$. Sufficiency follows from $I(v)\ge v^2/2$; a subsequence of bounded $t/\sqrt k$ has a positive lower bound by the first Stirling estimate after summing. In the vanishing regime the errors are $o(LI(t/L))$, since $k\le L\le2k$ and $LI(t/L)\ge t^2/(2L)$, with $LI(t/L)$ of order $L$ when $t>L/2$. Thus both logarithms are $$-(1+o(1))LI(t/L).$$ In particular the exponent is $-(1+o(1))t^2/(4k)$ when $t=o(k)$.

#### Related work and scope.

The Ahlswede–Khachatrian theorem (Ahlswede and Khachatrian 1997) classifies extremal generating families without a change of rank. Hirschorn’s diagonal example already gives the lower threshold scale; the upper result here transfers the classical cross-intersection walk argument through the shades at a truncated prefix. Conjecture 6 is also the combinatorial conjecture in Hirschorn’s companion work (Hirschorn 2019). Our result removes that hypothesis from the conditional tree theorem, not its separate hypotheses. Conjecture 3, the eventual cross-product formula, was already settled by Borg (Borg 2013). We do not give an exact replacement for any of the failed finite formulas.

#### AI Usage.

OpenAI Dot searched small uniform systems to identify the Fano witness and used a colex search to identify the non-shade counterexample. It derived the analytic counts, the cross-template comparisons, the short-prefix bridge proof and the logarithmic rate. The finite tables were checked by exact enumeration and by the displayed binomial sums.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, the Fano and hypergeometric calculations, the non-shade construction and its template table, the simultaneous shift and prefix argument, and the uniform bridge and parity-dependent estimates.





Ahlswede, Rudolf, and Levon H. Khachatrian. 1997. “The Complete Intersection Theorem for Systems of Finite Sets.” *European Journal of Combinatorics* 18: 125–36.





Borg, Peter. 2013. “The Maximum Product of Sizes of Cross-$t$-Intersecting Uniform Families.” <https://arxiv.org/abs/1312.3255>.





Frankl, Peter, Sang June Lee, Mark Siggers, and Norihide Tokushige. 2014. “An Erdős–Ko–Rado Theorem for Cross $t$-Intersecting Families.” *Journal of Combinatorial Theory, Series A* 128: 207–49. <https://www.renyi.hu/~pfrankl/2014-1.pdf>.





Hirschorn, James. 2008. “Asymptotic Upper Bounds on the Shades of $t$-Intersecting Families.” <https://arxiv.org/abs/0808.1434>.





———. 2019. “Nonhomogeneous Analytic Families of Trees.” *Transactions of the American Mathematical Society* 372 (5): 3001–18. <https://doi.org/10.1090/tran/7517>.




