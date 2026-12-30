# Exponential bounds for grid single-vertex flat folds (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Let $N(n)$ be the number of flat-foldable single-vertex crease patterns selected from $n$ equally spaced potential rays, with mountain–valley assignments and the symmetries used by Ouchi and Uehara. For even $n\ge8$ we prove

$$
 \frac{(\sqrt5)^n}{12500n^2}\le N(n)\le
 2\left(\frac{1+2\sqrt{13}}3\right)^n .
$$

These estimates give a lower exponential base strictly larger than $2$ and an upper base strictly smaller than $3$, answering the request for theoretical lower and upper bounds in Ouchi and Uehara's enumeration problem. The classical crimp reduction supplies both a necessary condition on runs of creases and a family of folds with independently chosen balanced runs.

## Original question

Ouchi and Uehara [1] investigate the number of flat-foldable patterns on a disk with $n$ equally spaced potential radial creases incident to its center. In Section 5 of their 2017 paper (p. 29; accepted manuscript, p. 10) they ask for theoretical bounds on the number, and the 2019 journal extension [2], Section 5, p. 421, repeats:
> Showing theoretical lower and upper bounds also remains open.

Ouchi's 2020 thesis [3], p. 53, again poses this counting problem. In particular, the experiments suggested that the proportion of foldable assignments among the $3^n$ possible mountain, valley and unfolded assignments decreases exponentially.

For even $n$, label the rays $0,\ldots,n-1$ with unit angle $2\pi/n$. A pattern assigns one of $M$ (mountain), $V$ (valley), and $F$ (unfolded) to each ray. An active ray is one labelled $M$ or $V$. We require at least two active rays and a flat folded state with the prescribed assignments, without self-penetration; a continuous rigid folding motion is not required. Let $N(n)$ count these patterns with the symmetries in [1], [2]. In addition to rotations and reflections, their enumeration normalizes the sign of the mountain–valley difference by exchanging $M$ and $V$ when necessary. In particular an equivalence class has at most $4n$ labelled representatives. The sequence $N(2k)$, $k\ge1$, is recorded as [OEIS A304932](https://oeis.org/A304932). Odd $n$ cannot have a nontrivial flat fold on this grid by the alternating-angle equality in Kawasaki's theorem.

The elementary exponential lower bound of order $2^n$ up to polynomial factors already follows from the case where every ray is active: for equal angles the number of labelled valid assignments is $2\binom{n}{n/2-1}$, by Hull [4] and Demaine–O'Rourke [5, Corollary 12.2.12]. We establish bounds with strictly improved exponential bases; no exact growth rate or existence of a growth-rate limit is claimed.

**Theorem.**
For every even $n\ge8$,
$$
\frac{(\sqrt5)^n}{12500n^2}\le N(n)\le
 2\left(\frac{1+2\sqrt{13}}3\right)^n. \tag{1}
$$
In particular,

$$
 \sqrt5\le\liminf_{\substack{n\to\infty\\2\mid n}}N(n)^{1/n}
 \le\limsup_{\substack{n\to\infty\\2\mid n}}N(n)^{1/n}
 \le\frac{1+2\sqrt{13}}3<3 .
$$

## The classical run reduction

We recall the precise folding rule used below. In a flat vertex fold (on a disk or a cone), suppose $r\ge2$ consecutive active creases have $r-1$ equal intervening angles $\alpha$ and the two outside angles $a,b$ are strictly larger than $\alpha$. Hull's Theorem 4 [4] states that the difference of the numbers of mountains and valleys in the run is zero for even $r$ and $\pm1$ for odd $r$. In the even case, any balanced assignment can be folded and fused, eliminating the $r$ creases and replacing the intervening and outside angles by the single angle $a-\alpha+b$ (Hull's Theorem 5).

The reverse of this fusion is a valid folding operation: if a pattern obtained by eliminating an even balanced run has a valid assignment, the original pattern with that run reinstated also has a flat folded state with the prescribed labels. This also follows from the explicit crimp equivalence in Demaine–O'Rourke [5, Lemma 12.2.6 and Corollaries 12.2.11–12.2.12]. A balanced word of positive even length always contains an adjacent opposite pair. Its intervening angle is a nonstrict local minimum, and the crimp eliminates the pair while merging three angles $s,\alpha,t$ into $s-\alpha+t$. Applying this until the run is empty leaves its outside angles merged to $a-\alpha+b$. Each step preserves flat-foldability in the reverse direction, by composing a crimp with the flat folding of the reduced cone. These classical rules, including their even-run and odd-run parity conditions, are also used in the subsequent fixed-pattern forcing-set work of Ouchi and Uehara [6].

## Upper bound

Consider a cyclic labelled word that contains at least one $F$. Rotate it so that it ends in an $F$, and cut the cycle just after that letter. Each nonempty maximal run of active rays has all its intervening angles equal to one unit; the flanking angles are at least two units. In the case of only one active run, the two outside angles could be the same sector, but such a fold is impossible: if the run has even length, its single larger angle and all the other unit angles cannot have equal alternating sums. If the run has odd length, Kawasaki's evenness condition already fails. Thus for valid nontrivial patterns the classical run condition applies, with the length-one condition trivial.

Let $b_\ell$ count words of length $\ell$ satisfying just this run balance rule, allowing $\ell=0$ for an empty run. The counts are

$$
 b_{2j}=\binom{2j}{j},\qquad
 b_{2j+1}=2\binom{2j+1}{j}=\binom{2j+2}{j+1},
 \qquad j\ge0.
$$

Every linear word under consideration is a concatenation of tokens, each consisting of an allowed run (possibly empty) followed by one $F$. This decomposition is unique. Let $U_s$ count words of length $s$ formed from these tokens, with $U_0=1$. Then

$$
 U_s=\sum_{\ell=0}^{s-1}b_\ell U_{s-\ell-1}.
$$

This deliberately overcounts because it enforces neither the global alternating-angle condition nor the deeper crimp restrictions. Set

$$
 H(z)=\sum_{j\ge0}\binom{2j}{j}z^{2j}=(1-4z^2)^{-1/2},\qquad
 B(z)=\sum_{\ell\ge0}b_\ell z^\ell .
$$

The above counts give $B(z)=H(z)+(H(z)-1)/z$, so $zB(z)=(1+z)H(z)-1$.
Define

$$
 z_*=\frac{3}{1+2\sqrt{13}},\qquad
 \rho=z_*^{-1}=\frac{1+2\sqrt{13}}3.
$$

Then $0<z_*<1/2$ and $(1+z_*)^2=4(1-4z_*^2)$, hence $z_*B(z_*)=1$. In particular

$$
 \sum_{\ell\ge0}b_\ell\rho^{-\ell-1}=1.
$$

Inductively $U_s\le\rho^s$: substituting the earlier bounds into the recurrence gives

$$
 U_s\le\rho^s\sum_{\ell=0}^{s-1}b_\ell\rho^{-\ell-1}\le\rho^s.
$$

Each equivalence class of valid patterns containing an $F$ has a representative among these $U_n$ words. The all-active patterns contribute at most $2^n$ classes, and $\rho>2$. Thus $N(n)\le U_n+2^n\le2\rho^n$.

## Lower bound

Write $n=2h$, with $h\ge4$. Assign $M$ to the opposite base rays $0$ and $h$. In each open semicircle, number the $h-1$ interior rays from $1$ to $h-1$, starting at its first base ray. Let $m$ be the largest even integer not exceeding $h-2$. In each semicircle assign $F$ to position $1$, place a word of length $m$ in positions $2,\ldots,m+1$, and fill any remaining positions with $F$. The allowed length-$m$ words are concatenations of tokens, each an even-length balanced $M,V$ run (possibly empty), followed by an $F$. All runs are therefore separated from the base rays and from other runs by at least one $F$.

Let $A_s$ denote the number of such words of length $s$. By the token decomposition,

$$
 \begin{aligned}
 A(z):=\sum_{s\ge0}A_sz^s
 &=\frac{1}{1-z(1-4z^2)^{-1/2}}\\
 &=\frac{1-4z^2+z\sqrt{1-4z^2}}{1-5z^2}.
 \end{aligned}
$$

The odd numerator term contributes no even coefficients. Thus $A_{2k}=5^k-4\cdot5^{k-1}=5^{k-1}$ for $k\ge1$. Write $A_{m,j}$ for the number of words with exactly $2j$ active rays, $0\le j\le m/2$. Choose the two semicircle words independently but require the same value of $j$. Their number is
$$
\sum_{j=0}^{m/2} A_{m,j}^2\ge\frac{A_m^2}{m/2+1}
 \tag{2}
$$
by the Cauchy–Schwarz inequality. Each pair produces a different labelled pattern, as the words occupy fixed positions.

We show that every such pattern is flat-foldable. Use angle units of $2\pi/n$. Delete the even balanced runs by the classical reduction. For a run with $r$ active rays, internal angles one, and flanking angles $a,b\ge2$, the new angle is $a-1+b\ge\max(a,b)+1$. Thus the other runs still have internal unit angles and flanking angles at least two; none crosses a base ray. The sum of the angles in the semicircle in which the run lies decreases by exactly $r$. Indeed, a sum $a+(r-1)+b$ is replaced by $a-1+b$. Moreover the alternating-angle sum is invariant under this deletion of an even number of creases: the two flanking terms have the same sign and the internal unit terms have alternating sum of the opposite sign, of magnitude one.

After all runs are deleted, the only surviving creases are the two distinguished base rays, both mountains, whose sector angles are equal to $h-2j>0$, by the matching condition. These form a valid two-panel cone fold. Reversing the deletions using the crimp equivalence described above gives a valid flat folded state of the original disk with every prescribed label. In particular the construction is sufficient for flat-foldability, not just for the necessary angle and mountain–valley constraints.

Each equivalence class contains at most $4n$ of the labelled patterns. As $m\ge h-3$, $m/2+1\le h$ and $A_m^2=5^{m-2}$, inequality (2) gives

$$
 N(n)\ge\frac{5^{h-5}}{4nh}
       =\frac{(\sqrt5)^n}{6250n^2},
$$

which implies the lower bound in (1).

## Relation to previous work

The crimp rules and exact counting when the set of active rays is fixed are classical [4], [5]. In particular the all-active equal-angle case already guarantees exponential growth, so the mere exponential-growth conjecture is not a new contribution. Theorem 8 of [2] bounds the number by the product of a balanced-twill count and a binomial coefficient. The bounds here instead apply to the aggregate of all possible active-ray sets, improving the exponential bases beyond the basic lower base $2$ and upper base $3$. They also imply exponential decay of $N(n)/3^n$.

The forcing sets of [6], the graph-coloring correspondence for given crease patterns in [7], the flip graph of the equal-angle vertex in [8], and random assignments on fixed crease patterns in [9] concern related but different enumerative questions. The present argument does not count layer orderings or determine the exact exponential rate of the grid-pattern sequence.

## References

1. K. Ouchi and R. Uehara, *Efficient Enumeration of Flat-Foldable Single Vertex Crease Patterns*, WALCOM 2017, Lecture Notes in Computer Science 10167, 19–29. [DOI](https://doi.org/10.1007/978-3-319-53925-6_2) · [accepted manuscript, p. 10](https://dspace.jaist.ac.jp/dspace/bitstream/10119/15105/1/23597.pdf#page=10).
2. K. Ouchi and R. Uehara, *Efficient Enumeration of Flat-Foldable Single Vertex Crease Patterns*, IEICE Transactions on Information and Systems E102-D(3) (2019), 416–422. [DOI](https://doi.org/10.1587/transinf.2018FCP0004) · [p. 421](https://www.jstage.jst.go.jp/article/transinf/E102.D/3/E102.D_2018FCP0004/_pdf#page=6).
3. K. Ouchi, *Research on Flat-Foldable Single-Vertex Crease Patterns*, PhD thesis, JAIST, March 2020. [Repository](https://hdl.handle.net/10119/16649) · [p. 53](https://dspace.jaist.ac.jp/dspace/bitstream/10119/16649/2/paper.pdf#page=59).
4. T. C. Hull, *Counting Mountain-Valley Assignments for Flat Folds*, Ars Combinatoria 67 (2003), 175–187. [Publisher](https://combinatorialpress.com/ars-articles/volume-067-ars-articles/counting-mountain-valley-assignments-for-flat-folds/) · [arXiv:1410.5022v1](https://arxiv.org/abs/1410.5022v1).
5. E. D. Demaine and J. O'Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*, Cambridge University Press, 2007, Chapter 12, 193–213. [Chapter DOI](https://doi.org/10.1017/CBO9780511735172.014).
6. K. Ouchi and R. Uehara, *Minimum Forcing Sets for Single-vertex Crease Pattern*, Journal of Information Processing 28 (2020), 800–805. [DOI](https://doi.org/10.2197/ipsjjip.28.800).
7. A. Chiu, W. Hoganson, T. C. Hull and S. Wu, *Counting Locally Flat-Foldable Origami Configurations Via 3-Coloring Graphs*, Graphs and Combinatorics 37 (2021), 241–261. [DOI](https://doi.org/10.1007/s00373-020-02240-2) · [arXiv:1910.01278v1](https://arxiv.org/abs/1910.01278v1).
8. T. C. Hull, M. Morales, S. Nash and N. Ter-Saakov, *Maximal origami flip graphs of flat-foldable vertices: properties and algorithms*, Journal of Graph Algorithms and Applications 26(4) (2022), 503–517. [DOI](https://doi.org/10.7155/jgaa.00605) · [arXiv:2203.14173v1](https://arxiv.org/abs/2203.14173v1).
9. T. C. Hull, M. Michelen and C. Yap, *On random locally flat-foldable origami*, preprint, 2025. [arXiv:2502.04279v1](https://arxiv.org/abs/2502.04279v1).

## AI Usage

OpenAI Dot developed the token generating functions and the matched-semicircle construction, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original counting question, the crimp equivalence, the two counting arguments, and relevant prior work.
