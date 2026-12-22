# The question

Problem 4.2 of Karasev, Tuncali and Valov (Karasev, Tuncali, and Valov 2007) asks, for a $k$-dimensional map $f:X\to Y$ between finite-dimensional compacta, whether a postcomposition $g:Y\to Z$ with $\dim Z\le\dim X-k$ can leave $g\circ f$ $k$-dimensional. The chapter attributes the question to a 2006 Banakh–Valov preprint. The 2007 problem chapter is the earliest statement verified here. Dimensions are covering dimensions; the dimension of a map is the supremum of its fiber dimensions.



**Theorem 1**. *For every pair of integers $0\le k<d$ and every $r\ge2$, there is an open continuous surjection $f:X\to Y$ between Peano continua, with $\dim X=d$ and every fiber of dimension $k$, for which the least possible dimension of a metrizable compact target of $g:Y\to Z$ subject to $\dim(g\circ f)\le k$ is $r+d-1-k$.*





*Proof.* Write $I=[0,1]$. Wilson (Wilson 1972) constructed an open continuous surjection $h:M\to I^r$ from the Menger universal curve, with Cantor-set fibers. Put $\ell=d-1-k$ and $$X=M\times I^\ell\times I^k,\qquad
 Y=I^r\times I^\ell,\qquad
 f(m,u,v)=(h(m),u).$$ The usual product formula for covering dimension with a cube gives $\dim X=d$ and all fibers dimension $k$. Both spaces are Peano continua, and $f$ is open.

Suppose a fiber of $g$ contains a nondegenerate continuum $K$. Put $p=h\times\mathrm{id}_{I^\ell}$. Every component $C$ of $p^{-1}(K)$ maps onto $K$: otherwise, for some $y\in K$, it misses the compact fiber $p^{-1}(y)$. In the compact space $p^{-1}(K)$, components equal quasicomponents, so finitely many clopen separators give one clopen set containing $C$ and missing that fiber. The restricted map $p^{-1}(K)\to K$ is open, since $p$ is open, and closed, since the source is compact. The clopen set therefore has nonempty clopen image missing $y$, contrary to connectedness.

Such a component $C$ is nondegenerate and $C\times I^k$ lies in a single fiber of $g\circ f$. Its dimension is at least $k+1$, again by the cube product formula. Thus if $\dim(g\circ f)\le k$, no fiber of $g$ contains a nondegenerate continuum. Compact metrizable totally disconnected spaces are zero-dimensional, so $g$ is light. Hurewicz’s dimension-lowering theorem applied to the closed surjection onto $g(Y)$ now gives $$\dim Z\ge\dim g(Y)\ge \dim Y=r+d-1-k.$$ Equality is possible with $g=\mathrm{id}_Y$. ◻



This exceeds $d-k$. For $k\ge1$, choosing $r=k+1$ even yields $\dim X=\dim Y=d$. When $k=d$, the constant postcomposition does satisfy the dimension bound.

# Related work

The open light map is Wilson’s; the result uses it to force any dimension-preserving postcomposition to remain light. It does not assert anything about the neighboring fiberwise embedding problem.

# AI Usage

OpenAI Dot developed the counterexample by combining the component behavior of open maps with cube products, checked the original question, and drafted the note.

# AI Reviewers

A separate OpenAI research agent verified Wilson’s open-light map, the component-surjectivity proof, the product fiber dimensions and the dimension-lowering argument, and checked the primary problem’s scope.





Karasev, Alexandre, Murat Tuncali, and Vesko Valov. 2007. “Topology in North Bay: Some Problems in Continuum Theory, Dimension Theory and Selections.” In *Open Problems in Topology II*, edited by Elliott Pearl, 697–710. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50065-X>.





Wilson, David C. 1972. “Open Mappings of the Universal Curve onto Continuous Curves.” *Transactions of the American Mathematical Society* 168: 497–515. <https://doi.org/10.2307/1996188>.




