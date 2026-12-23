#### Original question.

Biró, Hamburger, Pór, and Trotter (Biró et al. 2016, sec. 5, p. 878), first published online in 2015, asked:

> Is there a constant $q<2$ so that one always has $\dim^*(P)\le q+\operatorname{Idim}^*(P)$?

They suggest $q=4/3$. We answer the literal question and give the exact improvement over the entire positive-interval-dimension class. Their definition explicitly permits $\operatorname{Idim}^*(P)=0$ (Biró et al. 2016, sec. 4, p. 876).

Let $P=A\cup B$ be a bipartite poset, with $A,B$ antichains and every comparability directed from $A$ to $B$. A fractional realizer gives nonnegative weights to linear extensions, with weight at least one in each direction of every incomparable pair. Its minimum total weight is $\dim^*(P)$, with the usual value one for chains. For $\operatorname{Idim}^*(P)$ only the directions $a>b$ for incomparable $a\in A,b\in B$ are required.



**Theorem 1**. *For every bipartite poset $P$, $$\dim^*(P)\le \max\{2,1+\operatorname{Idim}^*(P)\}.$$ The best additive constant on $\operatorname{Idim}^*(P)>0$ is one. Under the original unrestricted definition the best additive constant is two.*





*Proof.* Set $D=\operatorname{Idim}^*(P)$. If $D>0$, then a cross incomparable pair exists and its required direction gives $D\ge1$. Let $w_L$ be an optimal family of interval weights totaling $D$. For every linear extension $L$ form $J_L$ by listing $A$ first in reverse of its order in $L$, then $B$ in reverse of its order in $L$. This is a linear extension. Add weight $w_L/D$ to each $J_L$, retaining all the original weights. For either direction of a same-side pair, if its original weight was $x$, its new weight is $$x+\frac{D-x}{D}=1+(1-1/D)x\ge1.$$ For a cross incomparable pair the original weights cover $a>b$, and the added weights cover $b>a$. Thus the resulting fractional realizer has total weight $D+1$.

For $D=0$, every cross pair is comparable. Two extensions that put $A$ before $B$ and have opposite orders on each side suffice. If either side has at least two elements, some incomparable pair requires weight one in each of two disjoint families of extensions, so the dimension is exactly two. This also supplies the sharp unrestricted example.

For positive-case sharpness let $A=\{a_0,a_1\}$ and $B=\{b_0,b_1\}$, with all cross relations except $a_0\parallel b_0$. The extension $a_1,b_0,a_0,b_1$ shows $D=1$. Together with $a_0,a_1,b_1,b_0$ it gives a realizer of weight two, which is minimal because an incomparable pair exists. This example has height two and no isolated points. ◻



#### Related work.

The original paper states the integral bound $\dim(P)\le1+\operatorname{Idim}(P)$ and the fractional bound with additive constant two. Hodor, Micek, and Trotter use the integral construction by reversing the restrictions of a single realizer extension (Hodor, Micek, and Trotter 2026). The fractional proof above instead averages the reversed restrictions of the entire optimal fractional solution. No other question in the source’s closing remarks is addressed.

#### AI Usage.

OpenAI Dot found the fractional averaging argument and sharp examples, checked the source conventions, and drafted this note.

#### AI Reviewers.

A separate OpenAI Dot audit checked the original definitions and distinct zero and positive cases, all incomparable-pair weight inequalities, and the sharpness examples.





Biró, Csaba, Peter Hamburger, Attila Pór, and William T. Trotter. 2016. “Forcing Posets with Large Dimension to Contain Large Standard Examples.” *Graphs and Combinatorics* 32: 861–80. <https://doi.org/10.1007/s00373-015-1624-4>.





Hodor, Jędrzej, Piotr Micek, and William T. Trotter. 2026. “On Dimension of Posets Excluding a Standard Example.” <https://arxiv.org/abs/2610.24774>.




