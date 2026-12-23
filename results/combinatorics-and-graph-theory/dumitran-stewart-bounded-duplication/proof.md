# The original question

On p. 68 of his thesis (A.-M. Dumitran 2015), immediately after Proposition 4.1.5, Dumitran writes that “it is quite probable a word like Stewart’s choral sequence is not in” the bounded prefix–suffix duplication closure, for any finite bound. The thesis was defended in 2015 (University of Bucharest, Faculty of Mathematics and Computer Science, n.d.) and deposited on arXiv in 2025. Proposition 4.1.5 shows that *unbounded* suffix duplication does generate the sequence. The bounded operations studied here may use both ends. Dumitran’s separate Conjecture 4.1.1 about the Fibonacci word was answered by Cabrera Salamanca and Smith (Cabrera Salamanca and Smith 2026).

# A uniform bound on growth

Write $s=\sigma^\infty(0)$, where $\sigma(0)=001$ and $\sigma(1)=011$. A prefix or suffix duplication of length $p$ prepends the first $p$ letters or appends the last $p$ letters of the current word, respectively. A chain of duplications is $K$-bounded if $1\le p\le K$ in each step; $p$ cannot exceed the current length.



**Theorem 1**. *Let $K\ge1$. If $u,v$ are finite factors of $s$ and $v$ is obtainable from $u$ by $K$-bounded prefix and suffix duplications, then $$|v|-|u|\le 2B(K)<\frac{27}{4}K^2,\qquad
B(0)=0,\qquad B(K)=9B(\lfloor K/3\rfloor)+3.$$ In particular no finite seed generates arbitrarily long factors of $s$ with a fixed cap $K$.*





*Proof.* Fix an occurrence of $v$. Undo the operations in reverse order by deleting the appropriate added block at each end. This gives nested occurrences of the entire derivation inside that occurrence of $v$. Index $s$ from zero. Say $n$ is a center of root length $p$ when $n-p\ge0$ and $$s[n-p:n)=s[n:n+p).$$ A right endpoint can move $n\mapsto n+p$ only at such a center, and a left endpoint can move $n\mapsto n-p$ only at such a center. We bound each endpoint path by ignoring the other endpoint.

The substitution gives $$s(3m)=0,\qquad s(3m+1)=s(m),\qquad s(3m+2)=1.$$ For $p\ge3$, the left half of the square contains all three residues modulo $3$. If $p\equiv1\pmod3$, the letter of residue $2$ is compared with one of residue $0$; if $p\equiv2\pmod3$, the letter of residue $0$ is compared with one of residue $2$. Thus $p=3q$. The number of positions of residue $1$ before $n$ is $$c(n)=\Big\lfloor\frac{n+1}{3}\Big\rfloor.$$ Restricting the two halves to residue $1$ gives an $s$-square of root length $q$ with center $c(n)$. A move of root length $3q$ preserves the residue of $n$ and projects to the corresponding move of root length $q$. For a right move the projected last letter $s(c(n)-1)$ is preserved, and for a left move the projected first letter $s(c(n))$ is preserved. This follows by comparing the last, respectively first, letters in the two equal projected root blocks. When $c(n)=0$ there is no large right move, so no undefined last letter is needed.

For $p=1$ there are exactly two possibilities: the center is $3m+1$ and $s(m)=0$, or it is $3m+2$ and $s(m)=1$. For $p=2$ only centers $3m$, with $m\ge1$ and $s(m-1)s(m)=01$, work. Indeed, at residue $1$ the left and right pairs would be $(1,0)$ and $(s(m),1)$, and at residue $2$ they would be $(0,s(m))$ and $(1,0)$. Centers too close to index zero to fit the square are excluded.

Consider a right path and keep track of its residue and projected last letter. A length-one move from residue $1$ to $2$ sets that letter to $0$. No move enters residue $1$ from another residue. The only small exit from residue $2$ goes to $0$, requires the projected last letter $1$, and preserves it; it therefore cannot follow a move $1\to2$. Away from residue $1$ the only other small move is the length-two move $0\to2$, which changes the projected last letter from $0$ to $1$. It can occur at most once.

For a left path use the projected first letter. A length-one move $2\to1$ sets it to $1$, and no move enters residue $2$ from another residue. The only small exit from residue $1$ goes to $0$, requires the projected first letter $0$, and preserves it; it cannot follow $2\to1$. The only remaining move is the length-two move $0\to1$, changing the projected first letter from $1$ to $0$, so it occurs at most once.

Thus each endpoint path has at most two small steps with total length at most $3$. These split it into at most three stretches of large steps, each of which projects to an endpoint path with cap $\lfloor K/3\rfloor$ and one third of the displacement. Induction gives $9B(\lfloor K/3\rfloor)+3$ for each endpoint, proving the first inequality. The recurrence gives $B(K)=(3/8)(9^{1+\lfloor\log_3 K\rfloor}-1)$, which proves the second. ◻



# Related work

Dumitran and Manea (M. Dumitran and Manea 2015) study the prefix–suffix duplication model and its algorithmic properties. Fici and Shallit (Fici and Shallit 2022) describe the wider family of Stewart words and determine their critical exponent, including nonattainment of $3$. A critical exponent concerns individual powers, not arbitrary sequences of short duplications; the argument here controls cumulative growth from any seed.

# AI Usage

An OpenAI research agent located the original question, checked related literature, and developed the projected endpoint invariant and the proof. The argument requires no computation.

# AI Reviewers

A separate OpenAI reasoning pass checked the source scope, every small-square residue, the projected first and last letter invariants, the length induction, and the reduction of two-ended duplication to independent endpoint paths. No Lean formalization is claimed.





Cabrera Salamanca, Diego, and Taylor J. Smith. 2026. “Generating Fibonacci Words via the Prefix–Suffix Duplication Operation.” <https://arxiv.org/abs/2607.20405>.





Dumitran, Adrian-Marius. 2015. “Algorithmical Aspects of Some Bio Inspired Operations.” PhD thesis, University of Bucharest. <https://arxiv.org/abs/2501.06949>.





Dumitran, Marius, and Florin Manea. 2015. “Prefix-Suffix Duplication.” In *Fundamentals of Computation Theory*. Vol. 9210. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-319-23660-5_13>.





Fici, Gabriele, and Jeffrey Shallit. 2022. “Properties of a Class of Toeplitz Words.” *Theoretical Computer Science* 922: 1–12. <https://doi.org/10.1016/j.tcs.2022.04.006>.





University of Bucharest, Faculty of Mathematics and Computer Science. n.d. “Teze de Doctorat.” <https://fmi.unibuc.ro/scoli-doctorale/scoala-doctorala-de-informatica/teze/>.




