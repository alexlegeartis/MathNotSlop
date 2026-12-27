# Joining Rich Words and Extending Seven-by-Seven Rich Squares

Primary: [Vesti (2013), OP6.2 and OP6.5: binary and ternary joinability obstructions, sharp minima, and universal 18-periodic extension of every 7x7 binary square.](https://arxiv.org/pdf/1312.4350v1#page=17). Full references: [refs.bib](refs.bib).

The accompanying supplementary material records exact finite certificates.
## Joining rich words

A finite word is rich if it has exactly $|w|+1$ distinct palindromic factors including the empty word. Let $\sigma(w)$ be its ordered longest palindromic prefix and suffix. Proposition 2.6 of Vesti's preprint [Vesti](https://arxiv.org/abs/1312.4350) (Proposition 2.5 in print) states the necessary condition for two rich words $u,v$ to have a common rich host: no distinct factors of $u$ and $v$ have the same $\sigma$. Open Problem 6.2 asks if this condition is sufficient.

### Theorem.

It is not sufficient, even over a binary alphabet.

### Proof.

The map $\sigma$ is injective on factors of a rich word by Bucci et al. (Theorem 6); the palindromic closure of a rich word is rich by Glen et al. (2009) (Proposition 2.6). If a rich host contains $u,v$, its palindromic closure contains their reversals as well. For distinct letters $a,b,c$, take $u=abc$, $v=ca$. Both are rich; the only mixed signature of $v$ is $(c,a)$ and no factor of $u$ has that signature. But $v^R=ac$ and $abc$ are distinct with signature $(a,c)$, a contradiction.

For binary words let $a,b\ge2$ and set $u=0^a101^b$, $v=1^b0^a$. The word $v$ is rich since each added letter contributes a new pure-power palindrome. For $u$ the successive zeros, first one, middle zero, first terminal one and subsequent ones gain respectively the pure zero powers, $1$, $010$, $101$, and the one powers $11,\ldots,1^b$. Since appending a letter can add at most one new palindrome, $u$ is rich.

Every nonconstant factor of $v$ is $1^s0^t$ with $\sigma=(1^s,0^t)$; the only factor of $u$ starting with one and ending with zero is $10$. A pure-power factor cannot collide with a distinct factor of $u$ having that power as both signature entries because the power would itself occur in $u$ and violate signature injectivity there. Hence the necessary condition holds. But $v^R=0^a1^b$ has the same signature $(0^a,1^b)$ as $u$: a longer palindromic prefix of $u$ would need a further pair of consecutive zeros after the first one, and a longer suffix is excluded symmetrically. The words are distinct, so no rich host exists.

The smallest ternary witness has total length five: singleton words can be included by appending a new letter if necessary; for total at most four the remaining two-letter pairs concatenate richly in some order (disjoint alphabets or binary concatenation, or a single common letter with an immediate length-two or length-three palindrome when it recurs). The verified binary minimum is ten, attained by $(001011,1100)$ and its complement and exchange. The accompanying checker exhausts all rich compatible pairs through total length ten, finding that all except this orbit already have one word contained in the other or have one rich concatenation. The two residual pairs are covered by the binary family. Thus no cutoff on possible host length is assumed.

## Extending a seven-by-seven square

Vesti [Vesti](https://arxiv.org/abs/1312.4350) (Proposition 5.2, Open Problem 6.5) proved that every binary six-square extends to a rich plane (every finite contiguous horizontal and vertical word is rich); a rich eight-square need not extend. We give the affirmative answer for seven.

### Lemma.

A word $w$ of length $p$ has rich bi-infinite periodic repetition if and only if $w^3$ is rich.

### Proof.

Let $t\le p$ be the least positive period. By Glen et al. (2009) (Theorem 2.14), richness is equivalent to every complete return to a nonempty palindrome being palindromic. If its length $L<t$, consecutive occurrence starts are at distance at most $t$; the return length is less than $2t\le2p$ and occurs inside $w^3$. If $L\ge t$, every two occurrences have the same phase modulo $t$, since equality on $t$ positions implies their separation is itself a period. Consecutive starts are thus $t$ apart. Reflection on the $L$ letters of the palindrome extends to the whole periodic word, since those positions contain all residues modulo $t$. The return of length $L+t$ is palindromic. Therefore every complete return is a palindrome; the converse is immediate.

### Theorem.

Every binary $7\times7$ square extends to an $18$-periodic rich plane in both coordinates.

### Construction.

Let $c_i\in\mathbb F_2^7$, $i\in\mathbb Z$, repeat the following period of bit masks: $$\begin{gathered}
 1,2,4,8,16,32,64,124,109,38,\\
 109,124,64,32,16,8,4,2.
 \end{gathered}$$ For each $x\in\mathbb F_2^7$ form $w_x=(c_i\cdot x)_{i=0}^{17}$. All $128$ words $w_x^3$ are rich, as the exact finite checker verifies by counting distinct palindromic factors (all have $55$ including the empty word). Independently, enumerating complete returns of palindrome lengths below the least period gives $12\,852$ successful checks. The lemma proves the infinite statement.

Given a $7\times7$ binary matrix $A$, define $B_{ij}=c_i^\top A c_j$ over $\mathbb F_2$. Its first seven masks are the coordinate basis, so the leading block is $A$. On row $i$ this is the repetition of $w_{A^\top c_i}$, and on column $j$ it is the repetition of $w_{Ac_j}$. Every finite row or column word is therefore rich. The same multilinear construction extends an arbitrary seven-sided binary box in any dimension to an array rich along coordinate lines. No minimum period claim is made.

## Related work

Rukavicka [Rukavicka](https://arxiv.org/abs/1904.10202) explicitly reposes the signature question but resolves the separate algorithmic common-host question. Vesti's observation that an array with strongly rich rows and columns can be extended periodically is prior. Our contribution is the explicit obstruction and universal extension to the missing side length, not a general decision algorithm for rich-plane extendibility. No equivalent later solution was found in the checked literature.

### AI Usage.

OpenAI Dot (Astra 6.2) derived the reversal obstruction, binary family and universal periodic masks.

### AI Reviewers.

Independent root AI review checked the original propositions, the analytic obstructions, periodic bridge and the finite certificates. No external or formal verification.

