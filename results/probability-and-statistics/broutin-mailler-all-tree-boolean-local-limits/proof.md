# Local limits of and/or trees without an ends restriction (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We remove the finite-ends condition from the local continuity theorem of Broutin and Mailler for randomly labelled and/or trees. For every fixed finite number $k$ of variables, the Boolean function law extends continuously to every locally finite rooted tree without unary vertices. The extension has a realization measurable in the labelled tree. Two trees that agree through depth $h$ can be coupled so that their functions disagree with probability at most $2^{k+1}/(h+4)$, and the order $1/h$ is sharp. The argument combines the earlier scalar disagreement recursion with a fair-boundary martingale, in a coupling of arbitrary tree completions.

## Original question

Fix an integer $k\geq1$. A rooted tree is labelled by independent uniform AND/OR connectives at internal vertices and independent uniform literals from $x_1,\neg x_1,\ldots,x_k,\neg x_k$ at leaves. As in [Broutin and Mailler (2015), Sections 2.1–2.2](https://arxiv.org/abs/1510.06691v1), all internal vertices have at least two children, and the tree is locally finite. The shape can be random, with the stipulated labelling law conditional on the shape. For unordered trees we sample the shape first and then label it independently, rather than sample uniformly from equivalence classes of labelled trees.

The authors establish local continuity of the Boolean function law when the limiting tree has finitely many ends, and ask [Broutin and Mailler (2015), Section 3.2, immediately after Theorem 3.6, p. 11](https://arxiv.org/abs/1510.06691v1):
> Most natural examples have finitely many ends, but it is natural to ask whether this condition is necessary.

They single out limits with infinitely many ends and leaves. In Section 2.4 (p. 6) they also ask whether the limiting Boolean function can be defined measurably from the labelled tree and whether a branching-growth restriction is needed. The revised manuscript [Broutin and Mailler (2017), Section 3.2, p. 10, and Section 2.4, p. 6](https://arxiv.org/abs/1510.06691v2) retains these questions; the article appeared in 2018 [Broutin and Mailler (2018)](https://doi.org/10.1002/rsa.20758). The 2014 Oberwolfach report [Mailler and Broutin (2014), pp. 2860–2863](https://ems.press/content/serial-article-files/46539#page=36) gives the broader convergence problem and preceding partial results. We answer the linked local continuity and measurable evaluation questions for every tree in the original fixed-$k$ model.

## 1. Statement

Let $\mathcal{F}_k$ be the set of all Boolean functions on $\{0,1\}^k$. For a rooted tree $t$, its truncation $t^{[h]}$ retains vertices of depth at most $h$; in particular, it does not record whether a vertex at depth $h$ has children beyond the truncation. For finite $t$, let $F(t)\in\mathcal{F}_k$ be the usual random evaluation.

**Theorem.**

There is an evaluation $F(t)$ for every finite or infinite locally finite rooted tree $t$ without unary vertices, measurable in its independently sampled original labels and agreeing with the usual evaluation on finite trees. The evaluations satisfy the gate recursion at every vertex, and the output at each fixed truth assignment is fair. Define
$$
 b_0=\tfrac12,\qquad b_{h+1}=b_h-\tfrac12 b_h^2 .
$$
If $t^{[h]}$ and $s^{[h]}$ are isomorphic, the two complete labelled trees admit a coupling with common labels at depths strictly below $h$ such that
$$
 \mathbb{P}(F(t)\ne F(s))
 \leq \min(1,2^k b_h)
 \leq \min\!\left(1,\frac{2^{k+1}}{h+4}\right).
$$
In particular, local convergence of deterministic shapes, or local weak convergence of random shapes with the stipulated conditional labelling law, implies convergence of evaluation laws in total variation. On a given labelled tree, evaluation after adding fresh independent uniform literals at the depth-$h$ frontier converges in probability to $F(t)$. The uniform order $1/h$ cannot be improved, even for $k=1$.


Here the local topology is agreement of rooted truncations at each fixed height. Total variation is $\|\mu-\nu\|_{\mathrm{TV}}=\sup_A|\mu(A)-\nu(A)|$. We will also see that the law of the function jointly with any fixed-radius labelled truncation converges.

## 2. One shared gate

Fix a truth assignment $a\in\{0,1\}^k$. A uniform literal has a fair truth bit at $a$. A uniform random gate of arity $r$ applied to independent fair bits also has a fair output, since its probability of outputting 1 is
$$
 \tfrac12\,2^{-r}+\tfrac12(1-2^{-r})=\tfrac12.
$$
Thus a finite tree evaluated with fair independent boundary bits has a fair truth bit at its root.

Consider two such evaluations with a common gate and $r\geq2$ pairs of child bits $(X_i,Y_i)$. Suppose the child pairs are independent across $i$, each coordinate is fair, and the gate is independent of the pairs. Write $d_i=\mathbb{P}(X_i\ne Y_i)$. Equal fair marginals imply
$$
 \mathbb{P}(X_i=Y_i=1)=\mathbb{P}(X_i=Y_i=0)=(1-d_i)/2.
$$
For a shared AND gate the two output bits disagree with probability $2\bigl(2^{-r}-\prod_i((1-d_i)/2)\bigr)$. For a shared OR gate the same calculation follows by complementation. Hence the disagreement probability at the parent is
$$
d=2^{1-r}\left(1-\prod_{i=1}^{r}(1-d_i)\right).\tag{1}
$$
This is the bivariate form of the pair-assignment recursion of [Broutin and Mailler (2015), Lemma 3.1](https://arxiv.org/abs/1510.06691v1). Here the paired evaluations may come from different tree completions with the same initial shape.

If every $d_i\leq b\in[0,1]$, the right-hand side of (1) is at most $A_r(b)=2^{1-r}(1-(1-b)^r)$. This is nonincreasing in $r$: for $u=1-b$,
$$
 1-u^{r+1}=(1-u^r)+u^r(1-u)\leq2(1-u^r).
$$
The binary case therefore gives the bound $b-b^2/2$, regardless of the other arities.

Now couple two tree completions of the same height-$h$ truncation by sharing all labels strictly above its frontier, and evaluating each frontier vertex with an independent fair bit in each completion. At the frontier the disagreement probabilities are $1/2$. Every true leaf of depth less than $h$ is common to the two shapes and uses the same literal, so its disagreement is zero. Distinct child pairs are independent, because their labels and respective boundary bits occur in disjoint subtrees. Induction from the frontier using (1) gives root disagreement at most $b_h$. This applies both to two finite continuations of a common shape and to two independent artificial boundary fillings of one shape. There is no bound required on the arities other than finiteness at each vertex.

The recurrence gives
$$
 \frac1{b_{h+1}}-\frac1{b_h}
 =\frac{1/2}{1-b_h/2}\geq\frac12 .
$$
In particular, $b_h\leq2/(h+4)$. As $b_h\to0$, the reciprocal increments tend to $1/2$, so $h b_h\to2$.

## 3. A function of the actual labels

Fix a shape $t$, finite or infinite, and sample all its original labels. Let $\mathcal{G}_h$ be the sigma-algebra generated by the actual labels at depths strictly less than $h$. For a fixed assignment $a$, define $p_h(a)$ as the conditional probability of output 1 when retaining these labels and filling every vertex of depth $h$ with an independent fair auxiliary bit. Thus a true leaf above the frontier uses its actual literal, and every frontier vertex, including one that happens to be a true leaf, receives probability $1/2$. These probabilities are computed by finite products at AND gates and one minus the product of complements at OR gates.

The sequence $(p_h(a))_{h\geq0}$ is a bounded martingale for $(\mathcal{G}_h)$. Indeed, condition on $\mathcal{G}_h$ and integrate over the next layer of actual labels. A true leaf in that layer reveals a fair literal bit. An internal vertex reveals a fair gate, applied to independent fair auxiliary bits one layer farther down. Its averaged output is also fair. These averaged frontier bits are independent across the vertices because the newly revealed labels and auxiliary bits are disjoint. The resulting frontier bits therefore reproduce the fair independent frontier used in the definition of $p_h(a)$. This proves
$$
 \mathbb{E}[p_{h+1}(a)\mid\mathcal{G}_h]=p_h(a).
$$

By bounded martingale convergence, $p_h(a)\to p_\infty(a)$ almost surely and in $L^1$. Perform two independent artificial fillings of the depth-$h$ frontier, using common actual labels above it. Their two outputs are conditionally independent Bernoulli variables of parameter $p_h(a)$. The shared-gate bound proves
$$
 \mathbb{E}[2p_h(a)(1-p_h(a))]\leq b_h\longrightarrow0.
$$
By bounded convergence, $p_\infty(a)(1-p_\infty(a))=0$ almost surely. Set $F(t)(a)=p_\infty(a)$, simultaneously for all $2^k$ assignments, on this full-probability event (and use a fixed default truth table otherwise). It is measurable in the original labels and has a fair bit at each assignment. If the tree is finite, then $p_h(a)$ is the ordinary truth bit once $h$ exceeds its height.

Apply the same definition in each descendant subtree. There are countably many vertices. On a common event of probability one, all limiting truth bits exist; the finite-product formulas for the conditional probabilities pass to the limits, giving the original gate recursion at every internal vertex. At a true leaf the limit is its ordinary literal bit. The evaluations of disjoint descendant subtrees are independent, being measurable functions of disjoint families of labels. All these assertions hold conditional on the shape, if it is random.

For a concrete approximation on the same labels, let $F_h(t)$ be the evaluation obtained by using fresh independent uniform literals at depth $h$, leaving the actual labels above unchanged. At each assignment, its output is conditionally Bernoulli of parameter $p_h(a)$ and conditionally independent of $F(t)(a)$ given $\mathcal{G}_h$. The latter has the same conditional parameter because the bounded martingale is closed by $p_\infty(a)$. Consequently
$$
 \mathbb{P}(F_h(t)(a)\ne F(t)(a))
 =\mathbb{E}[2p_h(a)(1-p_h(a))]\leq b_h.
$$
A union bound over the assignments proves convergence in probability of truth tables. For a finite-prefix predictor without auxiliary randomness, choose the bit $\mathbf{1}_{\{p_h(a)>1/2\}}$ at each assignment. Its conditional error $\min(p_h(a),1-p_h(a))$ is no larger than $2p_h(a)(1-p_h(a))$, so it satisfies the same bound.

## 4. Continuity, including random shapes

For any two shapes $t,s$ with isomorphic height-$h$ truncations, sample common original labels at depths less than $h$ and independent labels below, including at the frontier. The descendant evaluations at frontier vertices in the respective completions are independent fair bits at any fixed assignment, by the construction above. All distinct pairs of frontier bits are mutually independent given the shapes. The same induction with (1) thus gives a disagreement probability at most $b_h$ at every assignment, and the union bound yields $\mathbb{P}(F(t)\ne F(s))\leq2^k b_h$. Total variation is bounded by the coupling error. This proves local continuity, since for each $h$ the truncations of deterministically convergent shapes eventually agree. Finite truncations are dense in the shape space, so the resulting law is the unique continuous extension of the finite-tree law.

For random shapes $T_n\Rightarrow T$ in the local topology, each truncation $T_n^{[h]}$ converges in law to $T^{[h]}$ on a countable discrete space of finite rooted trees. This implies convergence in total variation: restrict first to a finite set carrying arbitrarily large probability under the limiting law. Write $\eta_{n,h}$ for the truncation laws' total variation distance. Choose a maximal coupling of these truncations and then complete each to a full shape conditionally on its own truncation. These conditional shape laws exist because the rooted-tree space is standard Borel. Given these shapes, use common independent prefix labels on the agreement event and sample all other labels with their prescribed conditional laws. The previous bound gives
$$
 \|\mathcal{L}(F(T_n))-\mathcal{L}(F(T))\|_{\mathrm{TV}}
 \leq \eta_{n,h}+\min(1,2^k b_h).
$$
First let $n\to\infty$ at fixed $h$, then $h\to\infty$. The same coupling matches any fixed-radius labelled truncation when $h$ exceeds that radius, proving the claimed joint convergence. The construction of $p_h$ is invariant under rooted isomorphisms and uses only finite labelled truncations; its limit also defines a measurable function of a random labelled tree.

## 5. Sharpness and the type of convergence

For $k=1$ on a complete binary tree of height $h$, the two assignments 0 and 1 give opposite bits at every leaf. Applying (1) with $r=2$ to these two evaluations on the same tree, the probability of a nonconstant resulting function is $c_h$, where $c_0=1$, $c_{h+1}=c_h-c_h^2/2$. Hence $c_h\sim 2/h$, by the same reciprocal-increment argument. This is the known scalar recursion from [Broutin and Mailler (2015), Lemma 3.1](https://arxiv.org/abs/1510.06691v1). On the infinite complete binary tree there are no actual literals, so the fair-boundary conditional probabilities are independent of the assignment and the limiting function is constant. The finite and infinite shapes agree through depth $h$, yet the total variation distance of their function laws is at least $c_h$. This establishes the sharp order of the uniform all-tree modulus.

The known leaf/no-leaf distinction also remains valid. If there are no leaves, all conditional probabilities are independent of the assignment. If there is a leaf, choose two assignments differing on the first variable. With positive probability, the chosen leaf is labelled by the corresponding literal taking value 1 at the first assignment and 0 at the second, every gate on the root-to-leaf path is AND, and every side subtree along that path evaluates to 1 at the first assignment. There are finitely many such gates and side subtrees, with independent labels and fair side-subtree outputs. On this positive-probability event the root differs on the two assignments.

Measurable evaluation does not mean independence from every possible finite boundary substitution. In the infinite complete binary tree, filling the frontier with zeros always gives 0, and filling it with ones always gives 1. In fact $0<p_h(a)<1$ for every finite prefix, since those two fillings have positive probability. The theorem gives convergence in probability for independent random boundary literals and an almost surely measurable limiting function, not eventual stabilization of arbitrary boundary evaluations.

## Related Work
[Pemantle and Ward (2006), Theorem 2.1, Lemmas 3.1 and 3.3](https://www2.math.upenn.edu/~pemantle/papers/ward.pdf) established the fair-boundary martingale on the homogeneous complete binary tree, with a $0/1$ limit and the conditional-variance recurrence $a_{h+1}=a_h-a_h^2$. The scalar recursion and binary dominance are also already in [Broutin and Mailler (2015), Lemma 3.1](https://arxiv.org/abs/1510.06691v1); their finite-end convergence proof uses finite trimming along finitely many spines. Our argument uses these ingredients in a coupling of two possibly different, arbitrarily inhomogeneous tree completions, with common true leaves at every depth and arbitrary finite arities. This yields the uniform all-tree continuity and label-measurable evaluation requested in [Broutin and Mailler (2015)](https://arxiv.org/abs/1510.06691v1), rather than a new homogeneous binary recursion.

The product-coupling argument for endogeny in invariant recursive tree processes is developed more generally by [Aldous and Bandyopadhyay (2005), Theorem 11](https://doi.org/10.1214/105051605000000142). The interpretability theorem of [Johnson, Podder and Skerman (2020), Theorem 1.7](https://arxiv.org/abs/1808.03019) concerns deterministic two-colour automata on Galton–Watson trees. [Broutin, Devroye and Fraiman (2020), Section 7.7](https://arxiv.org/abs/1805.09425v4) later establish convergence results for conditioned critical binary Galton–Watson trees with a single spine, even with biased random connectives. [Martin and Stasiński (2020), Section 3](https://arxiv.org/abs/1806.07838) discuss endogeny for alternating minimax recursions on homogeneous Galton–Watson trees. [Lindenstrauss and Talagrand (2022), Section 3](https://doi.org/10.1002/rsa.21069) study the different problem of balanced Boolean expressions with a growing number of variables. The present result does not assume a distribution of tree shapes. It concerns the original independent fair connective and uniform literal laws at fixed finite $k$, not biased connectives, dependent labels, circuits with shared descendants or sharp growing-$k$ thresholds.

## AI Usage
OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot researcher verified the proof, the precise source question and the related literature within the stated scope. No formalization or human review is claimed.

## References

- [Broutin and Mailler (2015)](https://arxiv.org/abs/1510.06691v1)
- [Broutin and Mailler (2017)](https://arxiv.org/abs/1510.06691v2)
- [Broutin and Mailler (2018)](https://doi.org/10.1002/rsa.20758)
- [Mailler and Broutin (2014)](https://ems.press/content/serial-article-files/46539#page=36)
- [Pemantle and Ward (2006)](https://www2.math.upenn.edu/~pemantle/papers/ward.pdf)
- [Aldous and Bandyopadhyay (2005)](https://doi.org/10.1214/105051605000000142)
- [Johnson, Podder and Skerman (2020)](https://arxiv.org/abs/1808.03019)
- [Broutin, Devroye and Fraiman (2020)](https://arxiv.org/abs/1805.09425v4)
- [Martin and Stasiński (2020)](https://arxiv.org/abs/1806.07838)
- [Lindenstrauss and Talagrand (2022)](https://doi.org/10.1002/rsa.21069)
