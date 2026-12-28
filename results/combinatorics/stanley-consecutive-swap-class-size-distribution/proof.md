# The Size Distribution of Consecutive-Swap Permutation Classes (2012)

## Question and theorem

On permutations of \([n]\), allow the swap of adjacent entries with consecutive values. Let \(c(n,r)\) count the equivalence classes of size \(r\), including the empty permutation as a unique class of size 1.

Immediately after Proposition 2.9, [Stanley (2012), p. 288](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2012/0003/0003/JOC-2012-0003-0003-a002.pdf#page=12) asks for their number for any given size \(r\), then treats \(r=1\) only. The same question is posed in the [2012 preprint, p. 10](https://arxiv.org/pdf/1208.3540v1#page=10).

Let \(R\) be the integral monoid algebra of positive integers under multiplication, with basis \([r]\), product \([a][b]=[ab]\) and unit \([1]\). Write \(F_1=F_2=1\) for the Fibonacci numbers and put
\[
 T(x)=\sum_{m\ge1}x^m[F_{m+1}],\qquad
 A(x)=x[1]+x^2[2]+2\sum_{m\ge3}x^m[F_{m+1}].
\]

**Theorem.** In \(R[[x]]\) the full distribution is
\[
 \sum_{n\ge0}\sum_{r\ge1}c(n,r)x^n[r]
   =\sum_{j\ge0}j!\left(A(x)-\frac{2T(x)^2}{1+T(x)}\right)^j.
\]
The right side has finitely many terms at every degree \(n\). The basis label multiplies the cardinalities contributed by different blocks.

## Proof

**Monotone blocks.** Start with an interval of \(m\) consecutive values written increasingly. An allowed swap changes only the relative order of one consecutive value-pair. Inversions in an equivalent word therefore occur only between consecutive values, and no two inverted pairs can share an endpoint (otherwise transitivity inverts a pair differing by two). Conversely every matching of the path on the interval is realized by swapping its disjoint edges in the increasing word. Relative orders determine the word, so the internal class contains \(F_{m+1}\) words. The same argument applies to decreasing intervals. These two monotone classes coincide for \(m=1,2\) and differ for \(m\ge3\), when the order of the extreme values is invariant.

In an increasing long block (length at least three), the first value is its minimum or that minimum plus one; the last is its maximum or that maximum minus one. In a decreasing block these statements reverse. The extreme endpoint required to meet a neighboring interval can appear on the appropriate boundary precisely for the corresponding orientation. Blocks of length one or two can be given either orientation within their single internal class.

**Admissible block data.** Partition \([n]\) into nonempty intervals \(I_1,\ldots,I_k\) of consecutive values, indexed in increasing value order. Specify an arbitrary word-order of these blocks, and give each long block its increasing or decreasing orientation. A short block has one flexible mark permitting both. Two successive blocks are mergeable if their labels are neighboring and the marks permit their common monotone direction: increasing for \(I_i I_{i+1}\), decreasing for \(I_{i+1}I_i\). The data are admissible if no boundary is mergeable.

Every class has admissible data. Start from singleton blocks of an arbitrary representative. Repeatedly merge any mergeable pair, first reorienting any short block by an allowed swap if necessary. Each merge stays in the same class and reduces the number of blocks. Termination yields admissible data.

In admissible data no swap can ever cross a block boundary. At a first such crossing, all earlier changes would have been internal. Non-neighboring disjoint intervals contain no consecutive value-pair across them. Neighboring intervals can cross only by their facing extreme values, and by the matching description each can appear on its facing boundary precisely in the mergeable orientation (or with a flexible mark). This contradicts admissibility. Conversely all independent choices of internal words can be realized by swaps within the blocks. Thus the size is \(\prod_i F_{|I_i|+1}\).

The admissible data are unique: on \([n]\) join consecutive values if they appear adjacent in some word in the class. Every path edge inside a block occurs in a monotone representative, and none crosses boundaries. Hence its components identify the blocks. Their word-order is invariant, and the order of extreme values identifies each long orientation. This rederives the structural ingredients of Stanley's Lemma 2.8 and Proposition 2.9, the latter explicitly crediting Joel Lewis for the Fibonacci size product.

**Inclusion-exclusion.** Fix the positive lengths \(m_1,\ldots,m_k\) in value order. Start with every block permutation and orientation assignment. For each neighbor label pair forbid two bad events: \(I_i\) immediately followed by \(I_{i+1}\) with both marks permitting increasing, or \(I_{i+1}\) immediately followed by \(I_i\) with both permitting decreasing. The class-size label \(\prod_i[F_{m_i+1}]\) is independent of the order and orientation assignment.

In any intersection of selected bad events, at most one direction on each edge is possible. The selected unoriented edges of the label-path form components of consecutive labels. A component of at least two blocks must appear as a contiguous run in the word, and all its directions must agree along the path: a change of direction requires two immediate predecessors or two immediate successors of the same block. Either of the two consistent directions fixes every long orientation in the component; short blocks have the unique flexible mark. A singleton component instead has one orientation choice at length one or two, and two at longer lengths. The \(j\) distinct components can be arranged in \(j!\) orders. Extra bad adjacencies between components are allowed in these intersection counts, as inclusion-exclusion cancels them.

Sum over lengths and edge sets. Components form a sequence in value order. A singleton component contributes \(A(x)\). A component of \(s\ge2\) blocks contributes \(2(-1)^{s-1}T(x)^s\), the sign for the \(s-1\) selected edges and the factor two for the direction. Therefore the one-component series is
\[
 B(x)=A(x)+2\sum_{s\ge2}(-1)^{s-1}T(x)^s
      =A(x)-\frac{2T(x)^2}{1+T(x)}.
\]
The \(j\) groups contribute \(j!B(x)^j\); summing over \(j\) proves the identity. The empty term \(j=0\) accounts for \(n=0,r=1\).

## Specializations and scope

Setting every \([r]\) to 1 gives \(B=x-x^2\) and Stanley's total class count. Sending \([r]\) to zero for \(r>1\) but \([1]\) to 1 gives \(B=x(1-x)/(1+x)\), his singleton count. For \(n=5\), the complete distribution is \(c(5,1)=14,\ c(5,2)=8,\ c(5,3)=10,\ c(5,5)=4,\ c(5,6)=4,\ c(5,8)=2\). The exact result is for all \(n,r\).

The specialization \([r]\mapsto r^t\) gives the generating series for each multiplicative moment \(\sum_r c(n,r)r^t\), integer \(t\ge0\); the specialized \(A,T\) are rational by the Fibonacci power formula.

The earlier structural decomposition and Fibonacci weights are credited to Stanley and Lewis. [Claesson (2022), Example 3.5](https://doi.org/10.5802/alco.202) gives an unmarked count via pattern rewriting; [Kuszmaul (2014), Theorem 4.5](https://arxiv.org/abs/1402.3881) gives a related generalized block decomposition. The new contribution is the class-cardinality-marked count, not the known unmarked or singleton specializations or other permutation relations.

## AI Usage and Reviewers

OpenAI Dot developed the marked inclusion-exclusion argument and exposition. A separate OpenAI researcher independently checked all mathematics, both original 2012 statements, the distribution through \(n=8\), and scoped prior work. No human peer review or formal proof-assistant verification is claimed.
