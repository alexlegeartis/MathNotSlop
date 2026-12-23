# Original questions

On p. 9 of (Úlfarsson 2010), Open Problem 1 asks for a bijection between permutations avoiding both $132$ and $321$ and the permutations in Proposition 3.9 (the identity and transpositions). Open Problem 2 asks for a bijection between the $13$-$2$ avoiders with one occurrence of $32$-$1$ and the nonidentity permutations in Proposition 3.12. Here the dash means the first two positions are adjacent and the third need not be. We write the two questions this way to make the pattern and length conventions explicit. The domain in the second bijection has length $n+1$ when the cycle target has length $n$; this shift is forced by the known enumerations. Proposition 3.12 describes its target as all single $2$- and $3$-cycles, with a small exception for its literal pattern formulation discussed below.

# The maximum split

Avoiding $13$-$2$ is equivalent to avoiding classical $132$: in any occurrence of $132$, the first up-crossing of the third letter’s value between the first two occurrence positions gives an adjacent ascent of type $13$-$2$. In a $132$-avoider all letters to the left of the maximum exceed all letters to its right. Conversely, if the two parts individually avoid $132$ and all left letters exceed all right letters, joining them around the maximum preserves avoidance.

Remove terminal maxima as long as possible. Unless the starting word was increasing, its remaining core is $L\,m\,R$ with maximum $m$, nonempty $R$, and a removed suffix $m+1,\ldots,N$, where $N$ is the input length. Write $r=|R|$; then $R$ uses $[r]$ and $L$ uses $\{r+1,\ldots,m-1\}$. Removing terminal maxima does not change the number $T$ of $32$-$1$ occurrences. With $d(L)$ the number of descents in $L$, there is an exact identity $$T(L\,m\,R)=T(L)+T(R)+r\,d(L)+R_1-1 .$$ Each descent internal to $L$ can be followed by any right letter, and the descent $m,R_1$ can be followed by any of the $R_1-1$ smaller right letters. These are all the occurrences not internal to one part.

# Zero occurrences: Open Problem 1

If $T=0$, then $L$ is increasing and $R$ starts at $1$. A descent to the right of that $1$ would make a $132$, so $R$ is increasing as well. Conversely this form avoids classical $321$: if a decreasing triple crosses the split, either two of its letters descend within one block, or the maximum starts a descending triple within the right block. Thus classical $321$ avoidance and $T=0$ agree in this domain.

Map the increasing word to the identity. Otherwise map the core to the transposition $(r\ m)$ in $S_N$. Conversely every pair $1\le r<m\le N$ recovers both increasing blocks and the removed suffix, so this is a bijection.

# One occurrence: Open Problem 2

Take input length $n+1$, and put $k=m-1$ for its core. The identity gives two cases.

1.  If $r\ge2$, then $L$ is increasing. The first letter of $R$ is $2$: the only alternative allowed by the identity is $1$, which would force all of $R$ to increase and give $T=0$. All letters larger than $2$ must appear in increasing order, by $132$ avoidance. The letter $1$ can occur anywhere after the initial $2$. Any word of this form avoids $132$ and has no internal $32$-$1$. Set $i$ to the position of $1$ in $R$ minus one and $j=r-1$. Then $1\le i\le j<k$. Map the word to the transposition $(j\ k)$ if $i=j$, and to $(i\ j\ k)$ otherwise.

2.  If $r=1$, the standardized $L$ has exactly one descent, and then has no internal $32$-$1$. Its first increasing run is an interval $[u,v]$ in $[m-2]$ with $u\ge2$. Indeed a value strictly between the run’s first and last that appears in the second run would make a $132$, and the second run starts below the last value of the first. Conversely the interval followed by its increasing complement gives exactly such an avoider for every $2\le u\le v\le m-2$. Put $i=u-1$ and $j=v$ and map to the other orientation $(i\ k\ j)$.

The largest moved label recovers $k$, and the cycle type and orientation recover the case and the parameters. In the first case put $r=j+1$, put $1$ at position $i+1$ after the initial $2$, and fill the remaining right positions and the left block increasingly. In the second case take $(u,v)=(i+1,j)$ and unstandardize the forced left block by adding $1$; the right block is $(1)$. Both inverses append the forced suffix. The fiber with largest moved label $k$ has $(k-1)^2$ elements.

#### The literal conjugacy class.

The forbidden pattern in Proposition 3.12 occurs exactly when the first value is $n-1$ and the three largest values occur in order $n-1,n,n-2$. For $n\ge4$, this cannot happen in a single transposition or $3$-cycle: once $1$ maps to $n-1$, if either $n$ or $n-2$ moves, it is the third point of the $3$-cycle and its predecessor is $n-1$, preserving the opposite order. If a cycle has length at least four, relabel consecutive points to $1,n-1,n,n-2$. If there are two nontrivial cycles, assign an edge $1\mapsto n-1$ in one and $n\mapsto n-2$ in the other. In each case a conjugate has the forbidden pattern. At $n=3$ the literal invariant avoidance class has four elements, as listed in the source, rather than six: it excludes the conjugacy class of the two $3$-cycles. The cycle-family bijection holds even there, but not a bijection with that smaller literal class.

# Related work and scope

Simion and Schmidt (Simion and Schmidt 1985) enumerated the classical avoidance class of Open Problem 1. Mansour (Mansour 2004, Corollary 3.9) gave both numerical formulas for the vincular classes. Our maps are direct inverses between the structures in Úlfarsson’s questions and do not claim new counting formulas.

# AI Usage

OpenAI Dot selected and screened the questions, derived the maximum-split identity and the two inverse maps, and checked by direct enumeration that they fill the stated cycle classes through input length eight.

# AI Reviewers

A separate OpenAI research agent checked the cases of the split identity, both inverses, and the necessary length shift and exceptional literal class.





Mansour, Toufik. 2004. “Permutations Restricted by Patterns of Type $(2,1)$.” *Ars Combinatoria* 71: 201–23. <https://arxiv.org/abs/math/0202219>.





Simion, Rodica, and Frank W. Schmidt. 1985. “Restricted Permutations.” *European Journal of Combinatorics* 6: 383–406. <https://doi.org/10.1016/S0195-6698(85)80052-4>.





Úlfarsson, Henning Arnór. 2010. “Equivalence Classes of Permutations Avoiding a Pattern.” <https://arxiv.org/abs/1005.5419>.




