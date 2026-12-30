# Additive functional equations with opposite powers (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original problem

Bruce Ebanks, [*Characterizing ring derivations of all orders via functional equations: results and open problems*](https://doi.org/10.1007/s00010-014-0256-8), *Aequationes Mathematicae* 89 (2015), 685–718, published online on 11 March 2014, asks in [Problem 3.7, p. 701](https://link.springer.com/content/pdf/10.1007/s00010-014-0256-8.pdf#page=17):

> Let $j-1>-k>1$. Find the general solution of
> $$
>  A(x^{j+k})+x^jB(x^k)=0,\qquad x\in K\setminus\{0\},
> $$
> among additive maps $A,B:K\to K$.

In [Conjecture 3.8, p. 702](https://link.springer.com/content/pdf/10.1007/s00010-014-0256-8.pdf#page=18), he proposes that whenever $j,k,j+k$ are nonzero the solutions of (23) are precisely those in his equation (24),
$$
 A(x)=cx+kD(x),\qquad B(x)=-cx-(j+k)D(x),
$$
with $c\in K$ and $D$ a derivation. Here $K$ is a commutative field of characteristic zero. A derivation is an additive map obeying $D(xy)=xD(y)+yD(x)$.

## Result and scope

Let $K$ be a field of characteristic zero and $m,n$ positive integers. If additive maps $A,B:K\to K$ satisfy $A(x^m)+x^{m+n}B(x^{-n})=0$ for every nonzero $x$, then $A(x)=cx-nD(x)$ and $B(x)=-cx-mD(x)$ for a constant $c\in K$ and a derivation $D$ of $K$. A bivariate polynomial interpolation on a rational grid gives the proportionality of the two normalized additive maps without any regularity assumption. The result completes the remaining opposite-power cases in Ebanks's Problem 3.7 and Conjecture 3.8.

One historical question comprising Problem 3.7 and the linked Conjecture 3.8. The new argument concerns two independent additive maps with opposite powers over general characteristic-zero fields. The real-field, divisible-exponent, positive-power and unit-power results are credited in the proof. Neither higher-order derivations nor positive-characteristic fields are claimed.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope.
