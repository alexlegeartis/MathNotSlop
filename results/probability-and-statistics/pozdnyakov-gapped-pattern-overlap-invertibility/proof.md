# Nonsingularity of the overlap matrix for gapped patterns (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The reduced overlap matrix introduced by Pozdnyakov for the waiting time of a two-box gapped pattern in an i.i.d. sequence is nonsingular. This proves the solvability conjecture in his Remark 4.1 (2008) and in fact gives uniqueness of the solution. The proof uses a signed combination of the gambling teams: a kernel vector forces zero capital on every history up to the first occurrence, and isolating the first entrant yields a triangular system of matching templates. The argument also covers his discounted matrix and the additional suffix marking used without the original subword restriction.

## Original question
Pozdnyakov [1] gives a method for the waiting time of a gapped pattern using a compressed matrix of overlaps. In Remark 4.1 (p. 6 of the author's manuscript), he asks about the existence of a solution of system (1), and writes:

> It seems safe to conjecture that a solution always exists.

We use the original notation and recall the matrix precisely. Let $Z_1,Z_2,\ldots$ be independent identically distributed random letters from a finite alphabet $\Omega$, with $\pi(a)=\Pr(Z_1=a)>0$ for each $a\in\Omega$. Let $P,S$ be nonempty words of lengths $p,s$, and fix integers $0\le d_1\le d_2<\infty$. A *motif* is any word of length $p+d+s$ beginning with $P$, ending with $S$, and having arbitrary letters in a gap of length $d\in[d_1,d_2]$. Write $\tau$ for the time at which a motif is first completed. Write $\widehat C$ for the motif words in which no motif is completed strictly before the last letter. These are precisely the motif words that can be observed at the first occurrence: one direction follows from the definition of $\tau$, and the other by starting with the word itself.

The source initially assumes that $S$ is not a subword of $P$. Group the words in $\widehat C$ according to their length and the positions of all occurrences of $P$. The *template* of a word is obtained by retaining the letters of every complete copy of $P$ and of the terminal $S$, and replacing its other letters by stars. At time $\tau$ the ending scenario is the template of the longest motif suffix. Let $T_1,\ldots,T_N$ denote the distinct templates. Each has a representative in $\widehat C$.

For templates $E,T$, of lengths $m,n$ respectively, define
$$
 \delta(u,v)=
 \begin{cases}
 1,&v=*,\\
 \pi(v)^{-1},&u=v\in\Omega,\\
 0,&\text{otherwise},
 \end{cases}
\qquad
 W(E,T;\alpha)=
 \sum_{\ell=1}^{\min(m,n)}
 \alpha^{1-\ell}\prod_{j=1}^{\ell}\delta(E_{m-\ell+j},T_j),
$$
where $0<\alpha\le1$. Put $W(\alpha)_{ij}=W(T_i,T_j;\alpha)$ and $W=W(1)$. These are Pozdnyakov's overlap entries (Remark 4.2 and discounted equation (3)). A star in the team template $T$ means a pause, not a demanded special symbol. The original system (1) asks for real stakes $y$ satisfying $Wy=\mathbf 1$.

When $S$ is allowed to be a subword of $P$, the source proposes in §7 a refinement of the marking: also retain the letters of the longest suffix of the motif word that is a prefix of $P$. Thus every shorter such suffix is recorded as well. In this case let the templates be the distinct refined templates.

**Theorem.**
For every choice of the alphabet, probabilities, words and gap interval above, $W(\alpha)$ is nonsingular for $0<\alpha\le1$, using the original templates under the subword restriction, and the refined templates otherwise. In particular, the system $Wy=\mathbf 1$ in Remark 4.1 has a unique real solution.

## Proof

### Terminal payoff
For each template $T_j$ start one gambler at every time $a$, just before observing $Z_a$. The gambler successively bets their entire capital on each specified letter of the template and pauses at stars. Matching a specified letter $c$ multiplies the capital by $\pi(c)^{-1}$, and a mismatch makes the capital zero. These are fair bets. No gambler can complete a template before $\tau$, since a complete match is itself a motif.

Fix $t=\tau$, and let $v$ be the longest motif suffix of length $m$, with template $E$. Any surviving or just-completing gambler started within $v$. Indeed, if the start $a$ were earlier, its elapsed length $k=t-a+1$ would satisfy
$$
 p+d_1+s\le m<k\le |T_j|\le p+d_2+s.
$$
It would already have matched the initial $P$, since $k>p$. This copy of $P$, together with the actual terminal $S$, would produce a longer motif suffix with gap $k-p-s\in[d_1,d_2]$, a contradiction.

For a start within $v$, consider an observed team prefix of length $\ell$. Each specified letter comes from a marked copy of $P$, the terminal $S$, or (in the refinement) the additional suffix of the template. If the prefix matches the actual observations, every wholly observed copy of $P$ is a complete copy in $v$ and is consequently recorded in $E$. A partly observed copy contributes a prefix of $P$ ending at time $t$. If its length exceeded $s$ under the subword restriction, $S$ would be a subword of $P$; hence it lies within the recorded terminal $S$. Under the refined marking, any such prefix is recorded in the longest prefix of $P$ that is a suffix of $v$. An observed portion of the team's terminal $S$ lies within the terminal $S$ of $v$, since it ends at $t$ and has length at most $s$. In the refined case the observed part of the additional suffix is itself a prefix of $P$ ending at $t$, and is likewise recorded. Thus all the matched specified letters are correctly recorded in $E$; conversely a match with the recorded letters is certainly a match with the actual letters.

It follows that the product in the definition of $W(E,T_j;\alpha)$ is the exact capital multiplier for the start of elapsed length $\ell$, including zero for a mismatch. With initial stake $\alpha^a$, this start contributes $\alpha^{t+1-\ell}$ times that product. Summing over starts yields the exact terminal capital $\alpha^t W(E,T_j;\alpha)$.

### Consequences of a kernel vector
Suppose $W(\alpha)y=0$ for a real vector $y=(y_1,\ldots,y_N)$. For team $j$, weight the initial stake at time $a$ by $y_j\alpha^a$; signed stakes are interpreted by taking real linear combinations of the fair betting processes. Denote the total signed capital of active or just-completed gamblers by $B_y$. Since no team completes before $\tau$, the stopped casino net gain is
$$
 X_{t\wedge\tau}=
  \left(\sum_jy_j\right)\sum_{a=1}^{t\wedge\tau}\alpha^a
  -B_y(t\wedge\tau),
$$
a martingale starting at zero.

Put $L_{\max}=p+d_2+s$ and $\pi_{\min}=\min_{c\in\Omega}\pi(c)>0$.
Up to the stopping time, at most $L_{\max}$ entrants per team can have nonzero capital, each bounded in absolute value by
$|y_j|\pi_{\min}^{-L_{\max}}$. Hence $B_y(t\wedge\tau)$ is uniformly bounded. Furthermore, disjoint blocks of the length of any fixed exact motif word independently produce that word with a fixed positive probability. Thus $\tau$ has finite expectation and is almost surely finite. The stopped net gain is dominated by an integrable constant plus $\tau\sum_j|y_j|$, so dominated convergence gives $\mathbb E X_\tau=0$.
On ending scenario $i$, the terminal-payoff identity gives
$$
 B_y(\tau)=\alpha^\tau(W(\alpha)y)_i=0.
$$
Consequently,
$$
 0=\left(\sum_jy_j\right)\mathbb E\sum_{a=1}^{\tau}\alpha^a .
$$
The expectation here is positive and finite, so $\sum_jy_j=0$.

It follows that $B_y(t\wedge\tau)=-X_{t\wedge\tau}$ is a bounded stopped martingale with zero terminal value. By conditional dominated convergence it equals zero at each finite time. Every finite word $w$ in which no motif is completed strictly before the last letter occurs as an initial segment with positive probability. Therefore its capital $B_y(w)$, computed from the empty past, is zero; the same holds for the empty word by convention.

### The first entrant
Let $w'$ be the word obtained by deleting the first letter of such a nonempty $w$. Its earlier prefixes also contain no completed motif. All entrants after the first in the experiment with $w$ contribute exactly $\alpha$ times the corresponding capital in the experiment with $w'$, since the observed letters are the same and their entry times differ by one. It follows that
$$
 B_y(w)-\alpha B_y(w')=0
$$
is the total capital of the entrants at the first position of $w$.

Suppose that $y\ne0$, and let $L$ be the largest template length among its nonzero coordinates. For every template $T_i$ of length $L$, choose an exact representative $v_i\in\widehat C$ of that length, and take $w=v_i$. A shorter team cannot contribute from the first position, because a complete match would have caused a strictly earlier motif completion. Longer teams have zero weight by the choice of $L$. The first-entrant relation now gives, for every such $i$,
$$
 0=\sum_{j:|T_j|=L}y_j\,\alpha\,
 \mathbf 1_{\{v_i\text{ matches }T_j\}}
 \prod_{k:T_{j,k}\ne *}\pi(T_{j,k})^{-1}.
$$
Order all length-$L$ templates by their number of specified coordinates in nondecreasing order. If $v_i$ matches $T_j$, every marked coordinate of $T_j$ is also marked in $T_i$: the prescribed complete copies of $P$ occur in $v_i$, the terminal $S$ is common, and the optional suffix is covered by the longest recorded suffix of $v_i$. A match between templates with equal marked-coordinate counts forces equality of the marked sets and of their letters, hence identical templates. Indeed, the marked letters determine all complete copies of $P$ in the representative and, in the refined case, the longest suffix that is a prefix of $P$: any recorded copy or suffix in one representative also occurs in the other representative of the same template, and conversely. Thus equality of templates means equality of the source's scenario classes.

The last system is therefore lower triangular, even with arbitrary tie-breaking, with strictly positive diagonal
$$
 \alpha\prod_{k:T_{i,k}\ne *}\pi(T_{i,k})^{-1}.
$$
It forces every $y_j$ of length $L$ to vanish, a contradiction. This proves the theorem.

In particular, choosing the unique solution of $Wy=\mathbf 1$ makes the terminal signed capital one. The same optional stopping identity at $\alpha=1$ gives $\mathbb E\tau=1/\sum_jy_j$, as in Pozdnyakov's Theorem 4.1. The generating-function endpoint $\alpha=0$ is trivial ($\mathbb E0^\tau=0$); it is not an endpoint of the matrix definition.

## Related work and scope
The gambling-team method for exact words is due to Li [2] and Gerber and Li [3]; nonsingularity for ordinary non-redundant word families, including the discounted matrix, was already used by Pozdnyakov, Glaz, Kulldorff and Steele [4, Sections 2.1–2.2]. The later treatment by Zajkowski [5] similarly assumes that no competing exact word contains another. Those exact-word matrices differ from the compressed matrix above: the latter groups motif words into star templates, retains nested ending scenarios and uses their longest suffix.

Pozdnyakov and Steele [6], in their treatment of variable-length scans with repeated copies of one word, already use the same compressed star-template technique. Their equation (1.13) and Theorem 1.5.1 (author manuscript §1.5.2, pp. 26–28) still assume the relevant linear system is solvable. The result here does not introduce the compressed technique; it establishes nonsingularity in the two-box model of Remark 4.1.

The distributions of waiting times for structured motifs have also been studied using semi-Markov and auxiliary Markov embeddings. Stefanov [7] treats the two-box model with each box appearing only once in the motif. Stefanov, Robin and Schbath [8] describe a semi-Markov approach for arbitrarily many boxes (as stated in their abstract; the full article was not available for comparison). Martin, Brooks and Mdziniso [9, Section 3.1] review auxiliary Markov constructions for motifs with variable gaps, including previous unrestricted distribution-computation methods. The result proved here is the invertibility of Pozdnyakov's particular reduced overlap system, not a new algorithmic possibility of computing motif waiting-time distributions. The discount and refined marking statements are extensions within the same method.

## AI Usage
OpenAI Dot developed the kernel-vector and first-entrant triangularity argument and prepared the mathematical exposition.

## AI Reviewers
A separate OpenAI Dot agent independently checked the proof, original question and related literature. No Lean formalization or human peer review is claimed.

## References

1. Vladimir Pozdnyakov. A note on occurrence of gapped patterns in i.i.d. sequences. *Discrete Applied Mathematics* 156(1):93–102, 2008. [doi:10.1016/j.dam.2007.08.026](https://doi.org/10.1016/j.dam.2007.08.026); [author's manuscript](https://vladimir-pozdnyakov.github.io/papers/gap1.pdf).
2. Shuo-Yen Robert Li. A martingale approach to the study of occurrence of sequence patterns in repeated experiments. *The Annals of Probability* 8(6):1171–1176, 1980. [doi:10.1214/AOP/1176994578](https://doi.org/10.1214/AOP/1176994578).
3. Hans U. Gerber and Shuo-Yen Robert Li. The occurrence of sequence patterns in repeated experiments and hitting times in a Markov chain. *Stochastic Processes and their Applications* 11:101–108, 1981. [doi:10.1016/0304-4149(81)90025-9](https://doi.org/10.1016/0304-4149(81)90025-9).
4. Vladimir Pozdnyakov, Joseph Glaz, Martin Kulldorff and J. Michael Steele. A martingale approach to scan statistics. *Annals of the Institute of Statistical Mathematics* 57(1):21–37, 2005. [doi:10.1007/BF02506876](https://doi.org/10.1007/BF02506876); [author's manuscript](https://repository.upenn.edu/bitstreams/8bedf1e4-b413-4d34-8a8f-78f20e5fff08/download).
5. Krzysztof Zajkowski. A note on the gambling team method. *Statistics & Probability Letters* 85:45–50, 2014. [doi:10.1016/j.spl.2013.11.003](https://doi.org/10.1016/j.spl.2013.11.003); [arXiv:1310.4316v2](https://arxiv.org/abs/1310.4316v2).
6. Vladimir Pozdnyakov and J. Michael Steele. Martingale methods for patterns and scan statistics. In J. Glaz, V. Pozdnyakov and S. Wallenstein (eds.), *Scan Statistics: Methods and Applications*, Birkhäuser Boston, pp. 289–317, 2009. [doi:10.1007/978-0-8176-4749-0_14](https://doi.org/10.1007/978-0-8176-4749-0_14); [author's manuscript](https://vladimir-pozdnyakov.github.io/papers/naus.pdf).
7. Valeri T. Stefanov. Occurrence of patterns and motifs in random strings. In J. Glaz, V. Pozdnyakov and S. Wallenstein (eds.), *Scan Statistics: Methods and Applications*, Birkhäuser Boston, pp. 351–367, 2009. [doi:10.1007/978-0-8176-4749-0_16](https://doi.org/10.1007/978-0-8176-4749-0_16).
8. Valeri T. Stefanov, Stéphane Robin and Sophie Schbath. Occurrence of structured motifs in random sequences: Arbitrary number of boxes. *Discrete Applied Mathematics* 159(8):826–831, 2011. [doi:10.1016/j.dam.2010.12.023](https://doi.org/10.1016/j.dam.2010.12.023).
9. Donald E. K. Martin, Hunter Brooks and Nonhle Mdziniso. Efficient computation of probability distributions of pattern statistics through auxiliary Markov chains – some considerations. *Methodology and Computing in Applied Probability* 28:59, 2026. [doi:10.1007/s11009-026-10287-6](https://doi.org/10.1007/s11009-026-10287-6).
