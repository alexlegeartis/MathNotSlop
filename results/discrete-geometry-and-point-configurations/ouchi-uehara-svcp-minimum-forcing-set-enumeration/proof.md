# Enumerating minimum forcing sets of single-vertex crease patterns (2019)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026.

## Abstract

For a fixed flat-foldable single-vertex crease pattern with a prescribed mountain–valley assignment, we compute the generating polynomial of its forcing subsets. A geometric crimp forest supports a two-state recurrence distinguishing a uniquely determined output sign from an output sign that can still be reversed. The recurrence gives an $O(n)$-gate nonnegative polynomial circuit for $n$ creases. Consequently the number of minimum forcing sets is computable in polynomial time, and all minimum forcing sets can be enumerated without repetitions, with polynomial delay and polynomial working space in the exact-angle comparison model. This answers the minimum-forcing-set enumeration question posed by Ouchi and Uehara in 2019 and repeated in 2020.

## The original question

A single-vertex crease pattern consists of $n$ distinct labelled crease rays in cyclic order meeting at the center of a disk. We fix its positive sector angles and a flat-foldable mountain–valley (MV) assignment $\mu$, writing $+1$ for mountain and $-1$ for valley. A subset $S$ of the rays is a *forcing set* if $\mu$ is the only flat-foldable assignment on this fixed geometry agreeing with $\mu$ on $S$. A minimum forcing set is one of least cardinality.

[Ouchi and Uehara (2019)](https://sites.ualberta.ca/~cccg2019/cccg2019_proceedings.pdf#page=186) (p. 176, Section 6) asked:
> Enumeration of minimum forcing sets of a given MV pattern is an interesting problem as well.

The same question appears in [Ouchi and Uehara (2020)](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_800/_pdf#page=5) (p. 804, Section 6) and in [Ouchi's doctoral thesis (2020)](https://dspace.jaist.ac.jp/dspace/bitstream/10119/16649/2/paper.pdf#page=58) (Chapter 5). The context is the paper's fixed single-vertex MV pattern; the adjacent question about arbitrary two-dimensional origami is separate. The authors already gave an $O(n^2)$-time algorithm producing one minimum forcing set and proved that its size is $n/2$ or $n/2+1$.

Define
$$
 H(z)=\sum_{S \mathrm{forcing}}z^{|S|}.
$$
We will compute all its coefficients. The coefficient of its first nonzero degree counts the minimum forcing sets, and the same recurrence will enumerate those sets efficiently. The original rays remain distinct: there is no quotient by rotation or reflection, nor do we count different layer orders of the same MV assignment.

## The geometric crimp forest

We recall the classical local crimp rules of Hull [Hull (2003)](https://arxiv.org/pdf/1410.5022v1#page=8) (Theorems 4–5) and Demaine and O'Rourke [Demaine and O'Rourke (2007)](https://www.cambridge.org/core/books/abs/geometric-folding-algorithms/simple-crease-patterns/52BAD5241DA5B042FEAE495C81FD734E) (Lemma 12.2.6 and Corollaries 12.2.11–12.2.12). If two consecutive creases have opposite signs and their intervening sector angle is a weak local minimum, they may be crimped away. The original assignment is flat-foldable if and only if the resulting assignment is flat-foldable. If the three consecutive affected angles are $L,\alpha,R$, the new angle is $L+R-\alpha$. For a maximal run of equal local-minimum sectors bounded by strictly larger angles, the signs of the creases in that run must balance if their number is even, and have total $+1$ or $-1$ if their number is odd. Hull's recursion uses these rules to count valid MV assignments, and credits Justin's earlier parenthesis representation. Crimp forests are used by Damian et al. [Damian et al. (2017)](https://arxiv.org/abs/1703.06373v1) for one-dimensional forcing sets and by [Ouchi and Uehara (2020)](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_800/_pdf#page=5) (Algorithm 1 and Lemma 13) for the cyclic single-vertex setting.

Here we describe the same reduction with abstract tokens, keeping the geometry independent of which original crease survives a crimp. Initially each of the $n$ rays is a labelled leaf token. If the current angles are not all equal, choose deterministically a maximal consecutive run of smallest sectors of angle $\alpha$, flanked by larger sectors $L,R$. Let $k$ be the number of tokens spanning this run, so there are $k-1$ internal sectors of angle $\alpha$.

The alternating sum of the sector angles is zero initially, by Kawasaki's theorem, and remains zero after any crimp: replacing three consecutive angles by $L+R-\alpha$ preserves the alternating sum. There cannot be just one larger sector outside the run, for the zero alternating sum would make that sector equal to $\alpha$ [Hull (2003)](https://arxiv.org/pdf/1410.5022v1#page=8) (footnote 2). Hence the flanking sectors occupy distinct positions (their angle values may be equal).

If $k$ is even, admissibility requires that the signs sum to zero. If $k$ is odd, the sum is $s\in\{+1,-1\}$. In either case one can repeatedly crimp adjacent opposite signs within the run: whenever both signs occur there is an adjacent opposite pair, its gap is $\alpha$, and the remaining internal gaps are still $\alpha$. A crimp at an end preserves the outside angle at that end unless the entire even run disappears. Thus an even run vanishes and the two outside angles become the single angle $L+R-\alpha$. An odd run becomes one new token of sign $s$, with the two outside angles unchanged. The resulting geometry is independent of the particular admissible signs. All these steps are reversible for the specified sign pairs by the classical crimp equivalence; the reduced geometry can be a cone, for which the same local criteria apply.

Record a node with the current run tokens as its children. The even node is a completed component, since it vanishes; the odd node is represented by its single output token and may later become a child of another node. Each token is consumed at most once. Every operation reduces the number of current tokens by at least two, so the resulting forest has $O(n)$ nodes and child incidences. Use a final root for the remaining equal-angle tokens. Their number is even and at least two, because the total signed difference $+2$ or $-2$ of the original valid assignment is preserved. The equal-angle criterion (also Lemmas 2–3 in [Ouchi and Uehara (2020)](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_800/_pdf#page=5) (p. 801)) requires exactly this signed difference.

It follows that the forest describes precisely the valid assignments by the following finite sign constraints.
- A leaf may take either sign.
- An odd run accepts child signs of total $+1$ or $-1$, and outputs that total.
- An even run accepts child signs of total zero and has no output.
- The final root accepts child signs of total $+2$ or $-2$ and has no output.

Necessity follows from the local balance criteria. Sufficiency follows by reversing the legal local crimps from a valid assignment of the final equal-angle configuration. Every disappeared even run independently extends the reduced configuration. The completed even components and the final root partition the original leaves. In particular, the entire grammar is fixed by the geometry, and the target $\mu$ determines the target signs of all leaves and odd output tokens.

## The two-state invariant

Let $N$ be a token node, that is, a leaf or an odd run. Denote its target output by $\sigma_N\in\{+1,-1\}$. Select a subset of its descendant leaves, fixing their signs to their values in $\mu$. Call this selection *good* if there is exactly one admissible completion with output $\sigma_N$, namely the target restriction. A good selection is *rigid* if no completion with the opposite output exists, and *flexible* if at least one such completion exists.

Let $R_N(z)$ and $F_N(z)$ count rigid and flexible good selections, respectively, with weight $z$ for each selected leaf. At a leaf,
$$
 R_N=z,\qquad F_N=1.
$$
A selection that is not good cannot be part of a global forcing set: an alternative completion with the same output can be substituted into the target assignment of the whole forest without changing any ancestor constraint.

Consider the children $i$ of a run or final root. For $s\in\{+1,-1\}$, put
$$
 A_s=\prod_{\sigma_i=s}R_i,\qquad
 P_s=\prod_{\sigma_i=s}(R_i+F_i),
$$
where the empty product equals 1. The descendant leaves of different children are disjoint. Thus we combine their good selections independently. A rigid child cannot change its output, and a flexible child can. Within each child its target output has a unique completion. It follows that an alternative admissible completion preserving the sum of child signs exists precisely when both a positive and a negative child are flexible: a pair of opposite target signs can be flipped together, and any nonempty sum-preserving flip set must contain both signs. The absence of mixed-sign flexibility therefore characterizes uniqueness at a fixed target sum.

**Even run.** The only admissible sum is zero. Its locally forcing polynomial is
$$
 E=A_+P_-+(P_+-A_+)A_-.
 \tag{1}
$$
The first term has no flexible positive child, and the second has at least one flexible positive child but no flexible negative child. These cases are disjoint and exhaust all good locally forcing selections.

**Odd run.** Suppose the target output is $s$. Under same-sum uniqueness, the opposite output $-s$ is attainable if and only if some sign-$s$ child is flexible. Indeed flipping one such child changes the sum by $-2s$. If none is flexible, every possible flip changes the sum in the other direction. Hence
$$
 R_N=A_sP_{-s},\qquad
 F_N=(P_s-A_s)A_{-s}.
 \tag{2}
$$
These equations prove the invariant inductively. There is no need to count the number of opposite-output completions: their existence alone is relevant.

## Terminal root and the global polynomial

At the final root the target sum is $2s$ and the permitted sums are $2s,-2s$. Under the same-sum uniqueness condition, attaining the opposite sum requires at least two flexible children of target sign $s$: their flips change the sum by $-4s$. If no $s$-child is flexible, the opposite sum is impossible. If exactly one is flexible, the opposite sum is impossible provided all $-s$-children are rigid, as same-sum uniqueness requires. Therefore the forcing polynomial for the final root is
$$
 G=A_sP_{-s}
   + A_{-s}\sum_{i:\sigma_i=s}F_i
                \prod_{\substack{j:\sigma_j=s\\j\ne i}}R_j .
 \tag{3}
$$

**Theorem.**
For a fixed valid MV assignment on a single-vertex crease pattern, the forcing-set polynomial is
$$
 H(z)=G(z)\prod_{N \mathrm{even}}E_N(z),
 \tag{4}
$$
with (1)–(3) evaluated from the leaves upwards.

*Proof.*
All the disappeared even roots and the final root have disjoint leaf sets and partition the creases. If one root permits an alternative completion under a selection of its leaves, that completion extends to a different global valid assignment by keeping the specified target choices of the other components. Conversely, if no root permits another completion then the target assignment is unique on all leaves. The local polynomials count exactly these selections by their cardinalities, with no overlapping alternatives. Their product counts each global forcing subset exactly once. $\square$

For example, consider $n$ equal sectors and write $a=(n+2)/2$ and $b=(n-2)/2$ for the majority and minority group sizes. All children of the final root are leaves, and (3) yields
$$
 H(z)=z^a(1+z)^b+a z^{a-1+b}.
$$
For $n=2$ this is $z^2+2z$; for $n=4$ it is $z^4+4z^3$. For $n\ge 6$ the unique minimum forcing set consists of all majority creases. At the other extreme, if all nonterminal runs remove a pair of original opposite-signed leaves and the last two leaves have equal signs, then
$$
 H(z)=(2z+z^2)^{n/2}.
$$
There are then $2^{n/2}$ different minimum forcing subsets, each of size $n/2$.

**Recovering the known minimum cardinality.**
The recurrence also recovers the source's Theorem 12 [Ouchi and Uehara (2020)](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_800/_pdf#page=5). Write $\nu(P)$ for the least degree with a nonzero coefficient of a nonzero polynomial $P$. If an odd token or a leaf contains $\ell$ original leaves, then
$$
 \nu(R_N)=(\ell+1)/2,\qquad
 \nu(F_N)=(\ell-1)/2.
$$
This follows from (2) by induction: choosing flexible rather than rigid at any child saves one selected leaf, and an odd run has one more majority child than minority child. Either term in (1) of least degree uses all rigid children of one sign and all flexible children of the other, giving $\nu(E_N)=\ell/2$. At the final root, let $k$ be its number of children and $L$ its total number of descendant leaves. The first term of (3) has least degree $L/2+1$; the second has least degree $L/2+k/2-1$. With the completed even components this gives
$$
 \nu(H)=\frac{n}{2}+\mathbf 1_{\{k\ge4\}}.
$$
The new result determines the number of subsets attaining that known minimum and provides their enumeration.

## Polynomial computation and enumeration

The differences $P_s-A_s$ in the formulas count selections with at least one flexible child. All formulas can be expressed using disjoint nonnegative sums and products. Within either sign group, use polynomials $D,B,T$ counting choices with zero, at least one, or exactly one flexible child, respectively. Begin with $D=1$, $B=T=0$. Appending a child with polynomials $R,F$ replaces these by
$$
 D'=DR,\quad
 B'=B(R+F)+DF,\quad
 T'=TR+DF.
$$
The alternatives are disjoint, according to whether the new child is flexible. Then $A_s=D$, $P_s=D+B$, $P_s-A_s=B$, and the sum in (3) is $T$ for the sign-$s$ group. This realizes (4) by $O(n)$ addition and multiplication gates with nonnegative integer coefficients.

Each polynomial counts distinct subsets of some of the original leaves. Its degree is at most $n$ and every coefficient is at most $2^n$. Ordinary coefficient convolution therefore yields polynomial bit complexity, for instance $O(n^3)$ integer operations on $O(n)$-bit integers. A straightforward construction of the geometric forest uses $O(n^2)$ exact sector-angle comparisons and additions or subtractions. For rational angles in a fixed angular unit, the bit lengths of the reduced angles remain polynomial in the input lengths. For arbitrary real angles the complexity statement is in the exact-angle comparison model.

Let $d=\nu(H)$, and store the coefficient tables of the polynomial circuit. The minimum forcing sets can be enumerated by the following coefficient-guided recursion, starting at output degree $d$.
- At a sum gate, take each summand with nonzero coefficient at the requested degree.
- At a product gate, take all splits of the requested degree into two nonnegative degrees for which both factor coefficients are nonzero.
- At a leaf gate $R=z$ include its labelled crease, and at $F=1$ omit it. The initial empty-product gates contribute the empty selection.

All alternative cases in the recurrence are disjoint. Products combine choices on disjoint leaf sets, and a subset fixes its degree split uniquely. Thus such derivations are in bijection with the forcing subsets of the prescribed degree. There are no duplicate outputs.

Every visited branch has an extension to a complete derivation, by coefficient pruning. A single unfolded derivation contains $O(n)$ nodes: at each geometry node just one group-state alternative is selected, and its children are processed once; the total child-incidence count in the forest is linear. At a product one need only examine at most $n+1$ degree splits, by the stored coefficients. Depth-first traversal therefore uses polynomial working space and polynomial work between successive outputs, including initialization and termination. This gives polynomial delay even when there are exponentially many minimum forcing sets.

## Related work and scope

Hull [Hull (2003)](https://arxiv.org/pdf/1410.5022v1#page=8) and the book [Demaine and O'Rourke (2007)](https://www.cambridge.org/core/books/abs/geometric-folding-algorithms/simple-crease-patterns/52BAD5241DA5B042FEAE495C81FD734E) establish the exact recursive crimp constraints and count all valid MV assignments. The forest and one-minimizer algorithms of Damian et al. [Damian et al. (2017)](https://arxiv.org/abs/1703.06373v1) and Ouchi and Uehara [Ouchi and Uehara (2019)](https://sites.ualberta.ca/~cccg2019/cccg2019_proceedings.pdf#page=186); [Ouchi and Uehara (2020)](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_800/_pdf#page=5) are the groundwork for our recurrence. We do not introduce these geometric reductions or the minimum-cardinality formula. The new ingredient is the target-specific same-output uniqueness and opposite-output existence invariant, including the terminal root's two-flexibility rule; this permits counting and output-sensitive listing of all minimum forcing subsets.

The earlier Miura-ori forcing-set algorithm [Ballinger et al. (2015)](https://arxiv.org/abs/1410.2231) concerns a different special geometry. [Ouchi and Uehara's enumeration of flat-foldable crease patterns (2019)](https://doi.org/10.1587/transinf.2018FCP0004), [Hull et al.'s origami flip graphs (2022)](https://arxiv.org/abs/2203.14173v1), [the random-assignment sampling results of Hull, Michelen and Yap (2025)](https://arxiv.org/abs/2502.04279v1), and [Nakajima's study of facet stacking orders and approximate counts (2024)](https://arxiv.org/pdf/2409.03240v1#page=15) concern different enumerated objects. In particular, Nakajima describes forcing-set ideas for general origami as a direction for future study.

The result here is for a prescribed assignment on a fixed flat-foldable single vertex. It does not answer the adjacent arbitrary two-dimensional forcing problem or make a claim about rigid foldability, layer-order counting, or symmetry classes.

## AI Usage
OpenAI Dot developed the two-state target-specific recurrence, the coefficient and enumeration arguments, and the mathematical exposition.

## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, geometric constraints, polynomial recurrences, complexity and enumeration proof, and relevant prior work.
