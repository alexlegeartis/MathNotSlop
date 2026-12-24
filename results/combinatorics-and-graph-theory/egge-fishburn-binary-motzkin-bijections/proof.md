# The original questions

A Fishburn permutation has no indices $i<i+1<j$ with
$\pi_i=\pi_j+1<\pi_{i+1}$. Let $F_n(\sigma_1,\ldots,\sigma_k)$ be the
Fishburn permutations of size $n$ avoiding the listed classical
patterns. Write $W_l$ for the binary words of length $l$ in which
consecutive $1$’s have at most one intervening $0$; let $M_n$ be the
length-$n$ Motzkin paths with exactly one ascent, meaning one maximal
nonempty run of up-steps.

In (Egge 2022, 23 and 29), Problems 7.13 and 8.16 ask for constructive
bijections from $F_n(321,1423)$ and $F_n(321,3124)$, respectively, to
$W_{n-1}$. Problems 7.14 and 8.17 ask for constructive bijections from
the same classes with $12\cdots n$ removed to $M_n$. Problem 8.18 asks
for a bijection from the vertices of $F_{n+1}(321,3124)$ with Egge’s
label $(1b)$ to $M_n$. All five questions specify $n\ge1$.

# Binary tiles and paths

Every nonzero word in $W_l$ has exactly one form $0^a1u0^b$, where
$a,b\ge0$ and $u$ is tiled by $1$ and $01$. Here and below $|u|$ is its
bit length. Write $d(u)$ for the number of $01$ tiles and define
$\tau(1)=F$, $\tau(01)=D$. The bijection
$$0^a1u0^b \longmapsto F^a U^{d(u)+1}\tau(u)D F^b$$ lands in $M_{l+1}$.
The down-steps match the ascent length. The prefix, suffix after the
last down-step, and intermediate word recover $a,b,u$. Both sets are
empty at $l=0$.

# Avoiding $1423$

We use the maximum-insertion tree of (Egge 2022, Proposition 7.4).
Rename its labels $X=(2x),G=(3),A=(1),Y=(2y),Z=(2z)$. Its root is $X$,
and the child rules are
$$X\to A,G,\quad G\to G,A,Y,\quad A\to Z,\quad Y\to Y,Z,\quad Z\to Z,A.$$
Each distinct child label identifies its insertion site via Egge’s
rules, so paths reconstruct permutations.

Omit the root label, so a permutation of size $n$ has a label word of
length $l=n-1$. The increasing path $G^l$ goes to $0^l$. The other paths
not visiting $Z$ have the forms $G^aA$ for $a\ge0$ and $G^aY^b$ for
$a,b\ge1$; send them to $0^a1$ and $0^{a-1}10^b$. These are precisely
the words with one $1$. A path visiting $Z$ has prefix through its first
visit either $G^aAZ$ or $G^aY^bZ$ with the same parameter ranges. Put
$(\alpha,\beta)=(a,0)$ or $(a-1,b)$, respectively. The prefix then has
length $\alpha+\beta+2$ and is recoverable from this pair. Encode the
subsequent complete cycles $Z\to Z$ and $Z\to A\to Z$ as tiles $1$ and
$01$, forming $u$. Let $t=1$ if the path ends at $Z$, and $t=01$ if it
ends with the remaining half-cycle $Z\to A$. Send the whole path to
$0^\alpha 1ut0^\beta$. These are all words with at least two $1$’s: find
the margins and parse the tiles, using the last tile to recover the
half-cycle. This proves 7.13, and the previous section proves 7.14.

# Avoiding $3124$

Now use (Egge 2022, Propositions 8.5–8.6). The states are $A=(1a)$,
$B=(1b)$, and integers $k\ge2$, with root $k=2$. A state $k$ has $k-2$
leftmost active sites leading to $B$, then one edge $P$ to $A$ and the
rightmost edge $R$ to $k+1$. State $A$ has a single edge $Q$ to $2$, and
$B$ has a single edge to itself.

Paths never reaching $B$ are tiled by $R$ and $PQ$ with an optional
terminal $P$. Send their tiles to $1$ and $01$, and a terminal $P$ to a
final $0$. This bijects them with the binary words avoiding $00$. Each
nonterminal $0$ has to be paired with the next $1$, giving the inverse.

Before the first edge into $B$, the path ends in a run of $r$
consecutive $R$-steps and its state is $2+r$. If the edge to $B$ has
rank $j$ among the $B$ sites from left to right, mark the $j$-th
$R$-step from the right in that final run. Write $a=j-1$, encode the
complete tiles before the mark by the binary tile word $u$, and let $b$
count self-edges after entry into $B$. The resulting $(u,a,b)$ satisfies
$l=|u|+a+b+2$. Conversely decode $u$, append $a+1$ steps $R$, take the
$B$ site numbered $a+1$, and follow $b$ self-edges. This recovers every
choice, even when $u$ itself ends in $R$-tiles.

Use the following images for these triples: $$\begin{array}{c|l}
 a\ge1 & 0^{a+1}1u0^b\\
 a=0,\ u\text{ empty} & 0^l\\
 a=0,\ u=tv,\ t\text{ first tile} & 0^{|t|-1}1v0^{b+2}.
 \end{array}$$ The rows give, respectively, all nonzero words with at
least two initial zeros, the all-zero word for each $l\ge2$, and all
nonzero words with at most one initial zero and at least two terminal
zeros. Each inverse reads the margins and the internal tiles. These
three classes form exactly the complement of the words avoiding $00$ in
$W_l$.

Finally swap the two images $1^l$ and $0^l$ when $l\ge1$, so that the
increasing path $R^l$ is assigned $0^l$. For $l=0$ no swap is needed.
This proves 8.16, and the tile-to-path bijection proves 8.17. For 8.18,
keep only the marked triple of a $B$-vertex of size $n+1$, and send it
directly to $F^a U^{d(u)+1}\tau(u)D F^b$. Its length is $n=|u|+a+b+2$;
the same inverse reads the triple and hence recovers the exact $B$ site.
There are no such vertices or paths at $n=1$.

# Related work

The counts are prior (Egge 2022, Propositions 7.12, 8.15) and (Zhuang
2018, Corollary 7). The new maps invert insertion choices. Section 10 of
Egge is outside our scope.

# AI Usage

OpenAI Dot derived the encodings and tested directly generated
permutations through size 12.

# AI Reviewers

Independent OpenAI review checked the source and inverses and replayed
the exhaustive test through size 12. The finite check is not used in the
proof.

## References

Egge, Eric S. 2022. “Pattern-Avoiding Fishburn Permutations and Ascent
Sequences.” <https://arxiv.org/abs/2208.01484>.



Zhuang, Yan. 2018. “A Generalized Goulden–Jackson Cluster Method and
Lattice Path Enumeration.” *Discrete Mathematics* 341 (2): 358–79.
<https://doi.org/10.1016/j.disc.2017.09.004>.


