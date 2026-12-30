# A Zimin characterization for formulas with reversal (2017)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Question and result

James D. Currie, Lucas Mol and Narad Rampersad introduced the generalized Zimin formulas $Z_{m,n}$ in [On avoidability of formulas with reversal (2017)](https://doi.org/10.1051/ita/2017013), [§5, p. 189](https://www.numdam.org/item/10.1051/ita/2017013.pdf#page=9); see also the [2017 preprint, p. 13](https://arxiv.org/pdf/1703.10522v1#page=13). Their Conjecture 5.1 asks whether a formula with $m$ two-way and $n$ one-way variables is unavoidable exactly when it divides $Z_{m,n}$. They prove the assertion for $n\le 2$ (Theorem 4.1). They also propose Conjecture 5.2: deleting both orientations of all two-way variables from an unavoidable formula preserves unavoidability.

**Theorem 1.** Conjecture 5.1 holds for every $m,n\ge 0$.

**Theorem 2.** Conjecture 5.2 is false. The formula
$$
yaXby\ \cdot\ bX^Ray
$$
is unavoidable, although deleting $X,X^R$ gives the avoidable ordinary formula $yaby\cdot bay$.

### Definitions

A formula with reversal is a finite set of words (its fragments) over formal symbols $x,x^R$, where $(x^R)^R=x$. A variable is two-way if both forms appear, one-way if exactly one appears. We omit absent variables, and interchange the names $y,y^R$ for a one-way variable if necessary so that its unmarked form occurs. A nonerasing morphism into ordinary words respects reversal if the image of $x^R$ is the reverse of the image of $x$. An occurrence of a formula requires the image of each fragment to be a contiguous factor of a common word; the factors need not share positions. The formula is unavoidable if every infinite word on a finite nonempty alphabet contains an occurrence, equivalently if sufficiently long finite words on each such alphabet contain an occurrence.

For symbolic words, $d$-reversal reverses the order and exchanges each symbol with its marked counterpart. Division $\phi\mid\psi$ means that a nonerasing morphism respecting $d$-reversal maps each fragment of $\phi$ to a factor of some fragment of $\psi$. Composition with an occurrence shows that a divisor of an unavoidable formula is unavoidable.

Take distinct target variables $x_1,\ldots,x_m,z_1,\ldots,z_n$. With $Z_0=\varepsilon$, let $Z_j=Z_{j-1}z_jZ_{j-1}$ be the ordinary Zimin word. Set
$$
C=x_1^\#\cdots x_m^\#,\qquad x_i^\#=\{x_i,x_i^R\}.
$$
Here products of sets are set concatenations. The generalized formula is $Z_{m,0}=C$ and $Z_{m,j}=Z_{m,j-1}z_jZ_{m,j-1}$, as in Definition 2.1 of Currie–Mol–Rampersad. Equivalently, expand a word $Z_j=q_1\cdots q_\ell$ by inserting one independently oriented marker block from $C$ before, between and after its ordinary letters:
$$
B_0q_1B_1\cdots q_\ell B_\ell,\qquad B_i\in C.
$$
Every such choice is a fragment of $Z_{m,j}$. For $j=0$ this gives just $C$.

## Proof of Theorem 1

The reverse implication follows from the unavoidability of $Z_{m,n}$ (Currie–Mol–Rampersad, Theorem 2.2) and composition. When $m=0$, the forward implication is the classical Zimin theorem for ordinary formulas, as stated in their Theorem 1.3. Assume henceforth $m\ge1$ and that $\phi$ is unavoidable.

### A simultaneous avoider of all avoidable ordinary projections

Let $X$ and $Y$ be the sets of two-way and one-way variables of $\phi$. For each subset $S\subseteq Y$, denote by $\psi_S$ the ordinary formula obtained by deleting every symbol outside $S$ and discarding empty fragments. This formula has $|S|$ variables; $\psi_\varnothing$ is the empty formula.

For every $S$ for which $\psi_S$ is avoidable, choose an infinite word $w^S$ on a finite alphabet avoiding it. Form the synchronous Cartesian product $w$ of these finitely many words, or take any infinite word if there are none. The product avoids every avoidable $\psi_S$: an occurrence would project letter by letter to an occurrence in the corresponding $w^S$. Images remain nonempty under coordinate projection. The simultaneous choice will allow the subset of surviving variables to be determined later.

### A spare phase

Put $q=m+1$ and define a new infinite word, indexed from zero, by
$$
W_i=(w_{\lfloor i/q\rfloor},\,i\bmod q,\,i\bmod 3).
$$
Its alphabet is finite. No factor of length at least two and its reversal can both occur: successive third coordinates differ by $1$ modulo $3$, whereas reversal changes the difference to $-1$. This is the directional tag used by Currie–Mol–Rampersad in Lemmas 3.6 and 3.7; retaining it separately from the $q$-phase makes the construction valid also when $q=2$.

By unavoidability there is an occurrence morphism $h$ of $\phi$ in $W$. For a two-way variable both $h(x)$ and its reversal occur, so $|h(x)|=1$ and $h(x^R)=h(x)$. At most $m$ of the $q$ residues of the second coordinate are used by these singleton images. Choose an unused residue $p$.

Let $\pi$ erase every letter whose second coordinate is not $p$ and send a retained letter to its first coordinate. Precisely one letter per consecutive $q$-block survives, so $\pi(W)=w$. The projection of a contiguous factor of $W$ is a contiguous, possibly empty factor of $w$.

Define $S=\{y\in Y:\pi(h(y))\ne\varepsilon\}$. By construction, $\pi(h(x))=\pi(h(x^R))=\varepsilon$ for every $x\in X$. Hence the nonempty images $\pi(h(y))$, $y\in S$, exhibit an occurrence of $\psi_S$ in $w$. From the choice of $w$, $\psi_S$ is unavoidable. With $s=|S|$, the ordinary Zimin theorem gives a nonerasing morphism $d$ taking each fragment of $\psi_S$ to a factor of $Z_s$; if $s=0$ take the empty assignment.

### Adjusting the phases and lifting the division

For an appearing variable form $v$, write $c(v)$ for the sequence of second coordinates of $h(v)$. It is a nonempty cyclic phase segment. For $x\in X$ the segments for $x$ and $x^R$ consist of the same singleton residue, which differs from $p$.

For $y\in S$ let $L_y=|c(y)|$, and let $k_y\ge1$ be the number of its occurrences of $p$. Replace $c(y)$ with a cyclic segment of the same starting phase and length
$$
L'_y=L_y+q(|d(y)|-k_y).
$$
This is the full-period length adjustment suggested in §5 of the original paper (p. 189), now applied only to the surviving variables. Indeed $L_y\ge (k_y-1)q+1$, so $L'_y\ge (|d(y)|-1)q+1>0$. Adding or removing whole periods changes the number of occurrences of $p$ by exactly the number of added or removed periods. The new segment has $|d(y)|$ occurrences of $p$ and the same first and last phase as before. For $y\notin S$ keep $c(y)$ unchanged; it is nonempty and has no occurrence of $p$.

Every fragment of $\phi$, after replacing its variable forms by these adjusted segments, still has cyclically consecutive phases. The original concatenation was a factor of $W$, and the first and last phases of every variable segment are unchanged.

Identify the non-$p$ residues $p+1,\ldots,p+m$ (modulo $q$) with the target markers $x_1,\ldots,x_m$, respectively. Define a nonerasing symbolic morphism $g$ as follows.

- For a two-way source variable whose singleton residue corresponds to $x_j$, set $g(x)=x_j$ and $g(x^R)=x_j^R$.
- For a one-way variable, replace each non-$p$ phase of its adjusted segment by the corresponding unmarked target marker. For $y\in S$, replace the $p$ positions in order by the letters of $d(y)$. Define the image of its unappearing marked counterpart by $d$-reversal of its image.

Thus $g$ respects $d$-reversal. In any fragment image $g(f)$, erasing the markers leaves exactly the $d$-image of the projection of $f$ onto $S$. If this projection is nonempty, its image is a contiguous factor of $Z_s$. Between consecutive ordinary letters are precisely the full marker blocks $x_1\cdots x_m$, ignoring marks. Before the first ordinary letter there is a suffix of a marker block, and after the last there is a prefix. Choose the corresponding interval in a block-expanded fragment of $Z_{m,s}$ and set its marker orientations to match $g(f)$. This is possible because every orientation in every marker block is independent. If the projection is empty, the entire cyclic segment avoids $p$, so it has length at most $m$ and fits inside a single marker block. Empty original fragments are automatic.

It follows that every fragment image is a factor of a fragment of $Z_{m,s}$, so $\phi\mid Z_{m,s}$. Since $s\le n$ and each fragment of $Z_{m,s}$ is a factor of a fragment of $Z_{m,n}$ by the defining recursion, $\phi\mid Z_{m,n}$. This also covers $n=0$ and $S=\varnothing$. For $m=n=0$ the empty formula case is immediate. $\square$

The criterion gives a finite decision procedure for unavoidability: every occurring variable image under a division has length bounded by the longest fragment of the finite target formula, so the possible morphisms can be enumerated. This does not give the least alphabet size for avoiding an avoidable formula.

## Proof of Theorem 2

The only two-way variable in $\phi=yaXby\cdot bX^Ray$ is $X$. Map $X,y$ to $x_1$, $a$ to $z_1$, and $b$ to $z_2$, extending by $d$-reversal. The two fragment images are
$$
x_1z_1x_1z_2x_1,\qquad z_2x_1^Rz_1x_1.
$$
The first is a prefix and the second a suffix of suitable fragments of
$$
Z_{1,2}=x_1^\#z_1x_1^\#z_2x_1^\#z_1x_1^\#.
$$
Consequently $\phi$ divides this unavoidable formula even without Theorem 1.

On deleting $X$ and $X^R$ we get the ordinary formula $\psi=yaby\cdot bay$. Its adjacency graph has left and right copies of the variables and an edge $u_Lv_R$ for each adjacent factor $uv$. Its entire graph is the path
$$
y_L-a_R-b_L-y_R-a_L-b_R.
$$
There is no nonempty free set, since the left and right copies of any chosen variable are in the same connected component. The Bean–Ehrenfeucht–McNulty and Zimin reducibility criterion states that an ordinary formula is unavoidable if and only if successive deletions of free sets reduce it to the empty formula; see [Clark (2001), Theorem 1.5.1, p. 11](https://www.lirmm.fr/~ochem/morphisms/clark_thesis.pdf#page=22). The adjective in Currie–Mol–Rampersad's Theorem 1.2 is inadvertently reversed. Since $\psi$ admits no first free-set deletion, it is avoidable. $\square$

Four base variables are the least possible for such a counterexample: deletion is the identity if $m=0$, trivial if $n=0$, and preserves unavoidability for $n=1$ by Lemma 3.6 of the original paper. For $n=2$ the original proof of Theorem 4.1, Cases 1(c) and 2(c), establishes the deletion property explicitly.

## Relation to earlier work

The classical ordinary characterization is due to [Bean–Ehrenfeucht–McNulty (1979)](https://doi.org/10.2140/pjm.1979.85.261) and [Zimin (1984)](https://doi.org/10.1070/SM1984v047n02ABEH002647). The product-word technique and directional tag occur in §3 (particularly Lemmas 3.6–3.7), and the full-period phase adjustment in §5 of the original reversal paper. The new step is the simultaneous avoidance of the avoidable ordinary projections, which permits the lift from only those one-way variables which survive the spare phase. The counterexample shows why using the entire one-way projection, as proposed in Conjecture 5.2, cannot work in general.

The authors' [2018 sequel, §7](https://arxiv.org/pdf/1711.08025v2#page=23) identifies the absence of a characterization in the four-variable case with three one-way variables as an obstacle to studying avoidance bases. Theorem 1 supplies the unavoidability characterization for all variable counts; it does not classify finite avoidance indices or determine larger avoidance bases.
