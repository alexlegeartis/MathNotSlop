# The question and the classification

> Is the extension of the symmetric power functor $\mathrm{SP}^n$ onto the category of ultrametric spaces and max–min measure-valued maps unique? *Cencelj, Repovš, and Zarichnyi, Section 6, p. 680 (Cencelj, Repovš, and Zarichnyi 2013).*

Write $E=[-\infty,+\infty]$, with bottom $\bot$ and top $\top$. A finite max–min law on $X$ is a function $\mu:X\to E$ of finite nonbottom support and maximum $\top$. Write $J_\omega X$ for these laws. A map pushes laws forward by maximizing on each fiber, with $\max\varnothing=\bot$. A kernel $K:X\to J_\omega Y$ has weight $K(x,y)$ at $y$. Kernel composition and identity are $$(L*K)(x,z)=\max_y\min\{K(x,y),L(y,z)\},\qquad
\delta_x(y)=\begin{cases}\top&x=y,\\ \bot&x\ne y.\end{cases}$$ On ultrametric spaces use nonexpanding kernels: the distance between laws is the infimum of $r>0$ for which they give the same total weight on each open $r$-ball. On complete spaces $JX$ denotes the completion of $J_\omega X$.

Fix $n\ge1$ and $G\le S_n$. Set $F_G X=X^n/G$ with distance obtained by minimizing the maximum coordinate distance over $G$. An *extension* agrees with $F_G$ on spaces and deterministic maps and respects kernel identities and composition. Equivalently, it is specified by a nonexpanding natural law $\theta_X:F_GJ_\omega X\to J_\omega F_G X$ compatible with units and composition: a kernel $K$ is sent to $\theta_Y\circ F_G K$ (Cencelj, Repovš, and Zarichnyi 2013, Theorem 2.2).



**Theorem 1**. *The extensions of $F_G$ are in bijection with families $(h_O)$ indexed by the orbits of $G$ on the $n$ positions. Each $h_O:E\to E$ is nondecreasing and fixes both endpoints. Writing $O(i)$ for the orbit of $i$, their laws on finite inputs are $$\theta_X([\mu_1,\ldots,\mu_n])([y_1,\ldots,y_n])
  =\max_{\sigma\in G}\min_{1\le i\le n}
       h_{O(i)}\bigl(\mu_i(y_{\sigma(i)})\bigr).
\tag{1}$$ The same parameters classify extensions of the completed monad on complete ultrametric spaces. Up to natural isomorphism, identify families differing by a permutation in the normalizer of $G$ in $S_n$. In particular, for $G=S_n$ there are continuum many extensions even up to natural isomorphism.*



For example, $h_c(a)=a+c$ on finite $a$, with endpoints fixed, gives a different symmetric-power extension for each real $c$. The usual extension is $c=0$.

# One uncertain coordinate

It suffices first to work on finite sets with a common equilateral distance $D>0$. All set maps between them are nonexpanding. Their spaces of finite laws are again $D$-equilateral. Naturality for the identity from a larger equilateral scale to a smaller one makes the tests independent of $D$. Finite supports in an arbitrary space are images of a common finite equilateral set: take $D$ at least the diameter of their union.



**Lemma 1**. *A natural transformation $\tau$ of normalized finite max–min laws to themselves on finite sets, preserving pure laws, applies the same nondecreasing endpoint-fixing function $h$ to every coefficient.*





*Proof.* For $a<\top$, let $h(a)$ be the weight at the first symbol after transforming $(a,\top)$. On any finite alphabet, merging the other symbols shows that a marked subtop coefficient $a$ always becomes $h(a)$. Pure laws give $h(\bot)=\bot$. By symmetry and normalization, both entries of $(\top,\top)$ remain $\top$. In $(\top,\top,b)$ the first two each remain $\top$ by separately marking one and merging the others. Merging the first two now shows that the first entry of $(\top,b)$ remains $\top$. This covers every marked top by lumping, so $h(\top)=\top$. Merging the first two symbols of $(a,b,\top)$ gives $h(\max(a,b))=\max(h(a),h(b))$, proving monotonicity. ◻



Fix $i$ and use an alphabet $A$ for its law; at every other position $j$ put a different deterministic symbol $d_j$ outside $A$. Map $A$ to label $i$ and $d_j$ to label $j$. Under any extension the resulting law on orbits of label tuples is pure, by naturality. Consequently the original output is supported on the fiber of the orbit $[1,\ldots,n]$. This fiber is canonically $A$: every orbit there has exactly one representative with labels in the order $1,\ldots,n$. The output gives a unary transformation $\tau_i$ on $A$, natural for all maps of $A$ by fixing the dummies, and preserving pure laws. The lemma gives $h_i$. Naturality when folding the dummies and $A$ into an arbitrary alphabet determines the output even when fixed symbols coincide. Permuting indices by $G$ and relabeling dummies identifies $h_i$ on each position orbit.

# Why there are no interactions between slots

Give the input laws disjoint tagged alphabets and introduce new distinct markers $m_1,\ldots,m_n$. On their finite union, define $K_i$ to replace only $m_i$ by $\mu_i$ and to fix every other symbol. Applied to the tuple of markers, the lift of $K_n*\cdots*K_1$ is the desired joint law. By functoriality it is the composite of the individual lifts.

At step $i$ there is exactly one active coordinate, so its possible values have weights $h_i(\mu_i(y_i))$. Every earlier choice and every remaining marker stays fixed. Since all tags are different, every tagged outcome has exactly one intermediate history, including after passage to $G$-orbits. Its weight is thus $\min_i h_i(\mu_i(y_i))$. Erasing tags maximizes over those choices giving the same orbit, proving (1). The one-slot tests recover every parameter, so the description is injective.

Conversely, using $h_i=h_{O(i)}$ in (1) is independent of representatives, produces a normalized law and preserves pure maps. Each $h_i$ commutes with finite maxima and minima. Before taking the orbit, a coordinatewise product of transformed kernels therefore respects composition: maximizing over intermediate ordered tuples distributes across the minimum of the $n$ coordinate weights. After taking the orbit, the two matchings before and after the intermediate tuple compose to one matching; simultaneous reindexing at that tuple leaves all the $h_i$ fixed. This proves the kernel identity on orbits as well.

The open $r$-ball classes in $F_G X$ are precisely the $G$-orbits of tuples of open $r$-ball classes in $X$. Taking the maximum of (1) over one such class gives (1) on the quotient alphabets. Thus matching input laws at scale $r$ matches output laws there, proving nonexpansiveness. No continuity of $h_i$ in the usual topology on the scalar interval is needed. On complete spaces the law extends uniquely by density; the unit and multiplication identities extend by continuity, using finite laws supported on finite laws as a dense subset at the second iteration. Conversely, testing any completed lift on finite equilateral spaces is legitimate since those spaces and their discrete law spaces are already complete. The same naturality and density then force (1).

# Isomorphism classes

On a finite equilateral alphabet an invertible kernel is a deterministic bijection. Indeed the nonbottom-support relation respects kernel composition; an invertible relation is a bijection, and normalization makes its unique row weight $\top$. Hence any natural isomorphism of lifts acts deterministically on the generic tuple $[1,\ldots,n]$. On every tuple it acts by substitution of that same word, by naturality for the map sending each label to the corresponding tuple entry (increase the equilateral distance if necessary). Its inverse is also a substitution, so each word uses every letter and is a permutation. A permutation induces a substitution on $G$-orbits precisely when it normalizes $G$: applying the substitutions to the generic orbit gives the conjugation condition. Conversely all these permutations work on deterministic maps. Applying them to the tagged one-slot tests shows that they intertwine two lifts only when the scalar families differ by their induced orbit permutation; (1) shows this suffices.

For $S_n$ there is a single parameter and no permutation that changes it. There are continuum many choices: the translations above give the lower bound. For the upper bound, a monotone function on $E$ is determined by its rational values together with its values at its countably many discontinuities.

# Related work and scope

Cencelj, Repovš, and Zarichnyi construct the identity-coefficient extension in Theorems 4.12 and 5.4 of (Cencelj, Repovš, and Zarichnyi 2013); their Section 6 contrasts the uniqueness known for probability measures with the max–min question. The freedom here comes from the order operations on the coefficient interval, not from a different matching metric. We address their ultrametric lifting question, not the other questions in that section about compact Hausdorff spaces or generalized ultrametrics.

# AI Usage

OpenAI Dot developed the coefficient classification, tagged-kernel argument and proof, and drafted the note.

# AI Reviewers

An independent OpenAI Dot agent checked the original question, the unary characterization, the absence of additional joint laws, the metric completion step and the normalizer action. No human review or formal verification is claimed.





Cencelj, Matija, Dušan Repovš, and Mykhailo Zarichnyi. 2013. “Max–Min Measures on Ultrametric Spaces.” *Topology and Its Applications* 160: 673–81. <https://doi.org/10.1016/j.topol.2013.01.022>.




