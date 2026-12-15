# One-Dependent Sources for Finitely Dependent Processes

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Every stationary $d$-dependent process on a standard Borel space is a $d$-block factor of a stationary one-dependent process. If $d\ge2$ and the output has $q$ symbols, the source can be taken uniform on $q^d$ symbols with independent symbols on each interval of length $d-1$. This answers a question of de Valk for $d=2$. We also give a version for dependent fields with connected observation windows on graphs.

## 1. The question

A sequence is $d$-dependent if its past through time $j$ is independent of its future from time $j+d+1$, for every $j\in\mathbb Z$. A $d$-block factor of $X$ has the form $Y_i=f(X_i,\ldots,X_{i+d-1})$ for a single measurable $f$. De Valk [1, pp. 24 and 156, nos. 25 and 11] asked whether some two-dependent processes are not two-block factors of one-dependent processes. The answer is no.

For binary outputs and $d=2$, take independent fair bits $(U_i)$ independent of the given process $Y$ and set, modulo two,

$$
X_i=(U_i,Y_{i-1}-U_{i-1}),\qquad Y_i=X_i^{(0)}+X_{i+1}^{(1)}.
$$

The two coordinates needed to recover a single output sit at adjacent times. A missing time therefore prevents that output from coupling the observations on its two sides. The next proof makes this precise.

**Theorem 1.** For every $d\ge1$, the stationary $d$-dependent sequences on a standard Borel alphabet are exactly the $d$-block factors of stationary one-dependent sequences. For $d\ge2$ we can choose the source with independent symbols on every interval of length $d-1$ and, for a finite output alphabet of size $q$, with uniform one-site law on $q^d$ symbols.

## 2. A local additive representation

Use the group $G=\mathbb Z/q\mathbb Z$ for $q$ symbols. For a general standard Borel alphabet, encode its elements by a Borel isomorphism onto a Borel subset of the circle group $\mathbb R/\mathbb Z$ [2, Theorem 15.6]. We identify the output with its encoding; the inverse can be extended measurably by a fixed default value off the image.

**Lemma 2.** One can sample $d$ summands of a prescribed $s\in G$ so that every proper subcollection has product Haar law, independently of the value of $s$.

*Proof.* Take the first $d-1$ summands independently with Haar law and the last to be $s$ minus their sum. If a proper subcollection includes the last summand, one of the first $d-1$ summands is missing. Conditional on the others, that missing summand makes the last one uniform by translation and reflection invariance. This is the usual additive sharing identity [3, p. 3]. □

*Proof of Theorem 1.* A $d$-block observation of a one-dependent sequence is $d$-dependent: past and future observations as above involve inputs only through $j+d-1$ and from $j+d+1$ respectively.

Conversely, given $Y$, apply Lemma 2 to each $Y_i$ with independent randomness across $i$, writing $Y_i=\sum_{r=0}^{d-1}S_{i,r}$. Place summand $S_{i,r}$ at time $i+r$. Thus

$$
X_j=(S_{j-r,r})_{0\le r<d},\qquad Y_i=\sum_{r=0}^{d-1} X_{i+r}^{(r)},
$$

where the coordinates here start at zero. The rule commutes with shifts, so $X$ is stationary if $Y$ is. The dependence argument itself does not require stationarity.

Observe $X$ through time $j$ and from time $j+2$. No interval $[i,i+d-1]$ meeting both sides can be fully observed: it contains the omitted time $j+1$. Conditional on $Y$, every incompletely observed group of summands contributes only independent uniforms, even across the two sides. These variables are independent of all complete groups and of $Y$, since their joint conditional law is constant. The complete groups on the left have $i\le j-d+1$; those on the right have $i\ge j+2$. Their starting indices are separated by at least $d+1$, so their outputs are independent across the gap, and the auxiliary draws are independent as well. This proves one-dependence, first for cylinder events and hence for the two full sigma fields.

An interval of length $d-1$ contains no complete group. Consequently all its observed coordinates are independent uniforms, giving the remaining assertions. □

## 3. Connected windows on a graph

Let a field on a countable locally finite graph with values in a standard Borel space be $d$-dependent if its restrictions to any two vertex sets at distance greater than $d$ are independent. For each vertex $v$ take a finite nonempty connected window $W(v)$, with each site belonging to finitely many windows. Suppose

$$
\operatorname{dist}(u,v)\le d\quad\Longrightarrow\quad
 \operatorname{dist}(W(u),W(v))\le1 .
$$

Every such $d$-dependent field is a local observation of a one-dependent field using these windows. Indeed, split $Y_v$ into summands indexed by $W(v)$ as above, and let each site store the summands it receives indexed by their origins. For sets $A,B$ at distance greater than one, a window contained in $A\cup B$ lies entirely on one side by connectedness. The origins of windows contained in opposite sides have distance greater than $d$, and the incomplete groups contribute independent uniforms as before.

For instance the balls of radius $\lceil(d-1)/2\rceil$ work, by following a shortest path. The conditional law of each group is symmetric in its indices, since the sum and the joint law of all but one summand determine the full law. Thus any graph symmetries preserving the window assignment and the output law preserve the source law as well, with indices transported by those symmetries.

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

1. V. de Valk. [One-dependent processes: two-block-factors and non-two-block-factors](https://ir.cwi.nl/pub/13206). CWI Tract 85, 1994. [Introduction, p. 24, no. 25](https://ir.cwi.nl/pub/13206/13206D.pdf#page=28); [Conjectures and open problems, p. 156, no. 11](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160).

2. A. S. Kechris. [Classical Descriptive Set Theory](https://doi.org/10.1007/978-1-4612-4190-4). Graduate Texts in Mathematics 156, Springer, 1995.

3. H. Corrigan-Gibbs. [Secret Sharing and its Applications](https://65610.csail.mit.edu/2023/lec/l18-secret-sharing.pdf#page=3). MIT 6.5610, Lecture 18, April 19, 2023.
