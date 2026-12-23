# The question

The point deck of a space $X$ is the *set* of homeomorphism types of $X\setminus\{x\}$, for $x\in X$. A space is reconstructible if no nonhomeomorphic space has its deck. For graphs we use the topology of their one-dimensional CW realizations, not combinatorial vertex deletion. Gartside, Pitz and Suabedissen asked (Gartside, Pitz, and Suabedissen 2017, Question 5.2):

> Is every (locally finite) topological graph topologically reconstructible?

The question does not impose connectedness. We give a negative answer in this scope and a separate positive theorem for connected graphs.

# Two forests and two cards

For $s=0,1$, take a one-way chain of vertices $v_0,v_1,\ldots$, attach a backward ray at $v_0$, and attach either one or two additional rays at each $v_i$, alternately, starting with $1+s$ at $v_0$. Denote this tree by $T_s$. All rays are proper copies of $[0,\infty)$, triangulated at the integers, and have no vertex at infinity. The branchpoints, joined whenever no other branchpoint intervenes, form a one-way ray. Its first vertex has valence $3+s$, so $T_0$ and $T_1$ are nonhomeomorphic.

Let $U$ be the topological sum of countably many copies of every connected locally finite tree with valences in $\{2,3,4\}$ and only finitely many branchpoints. These homeomorphism types are countable: with no branchpoints there is only the line; otherwise a finite tree of branchpoints records the finite core, together with the finite number of proper rays at each branchpoint. Components of a puncture of any such tree are of the same kind. Thus $U$ can absorb finitely many such components and the loss of any one component.



**Theorem 1**. *The spaces $X_s=U\sqcup T_s$ are nonhomeomorphic locally finite graphs. Each has deck $\{[X_0],[X_1]\}$, and each card type occurs continuum many times in both graphs.*





*Proof.* The sole component with infinitely many branchpoints is $T_s$. A deletion in $U$ leaves its type unchanged. Cutting a side ray or the backward ray of $T_s$ shortens it to another proper topological ray and detaches a line, absorbed by $U$. Cutting the edge $(v_i,v_{i+1})$ leaves a finite-branch prefix and a tail starting at $v_{i+1}$. Its cut edge is now a backward ray, so the tail has the type determined by the new starting phase. Deleting $v_i$ yields the same tail, finitely many lines and, if $i>0$, a finite-branch prefix. This exhausts the points. The interiors of the first and second chain edges realize both phases, giving continuum many occurrences of each. ◻



More generally, any primitive periodic word of period $m$ in the two hair counts gives $m$ distinct starting phases and hence $m$ pairwise nonhomeomorphic forests sharing their complete deck.

# What changes under connectedness

A *bare end* is an end represented by a proper terminal open ray without branchpoints or endpoints on that tail. Both ends of a line are bare. Write $h(Z)$ for their number and $b(Z)$ for the first Betti number with rational coefficients.



**Theorem 2**. *A connected locally finite topological graph $X$ is reconstructible if $b(X)<\infty$ or $h(X)<\infty$. In particular every connected locally finite topological tree is reconstructible.*





*Proof.* Compact connected metric graphs are covered by (Gartside, Pitz, and Suabedissen 2017), so assume $X$ noncompact. Let $Y$ have its deck. A card is $T_1$, and so is $Y$: an accumulation relation of one singleton at another would persist on removing any third point. Cards are therefore open; two such cards cover $Y$, giving second countability, and a card omitting a third point separates any two points. Each point has a finite-star neighborhood, by looking in an open card containing it. Hence $Y$ is a second-countable locally finite topological graph, with no isolated points. To see the graph description directly, the points of valence other than two are closed and discrete by the local stars. The complementary intervals join their incident stars or run to a free end; the components with no exceptional points are lines or circles. Subdividing these intervals, and each free tail into a proper chain, gives the usual realization. The local degrees observable across all cards are precisely those in the space.

If $X$ has a cycle, removal of an interior point of an edge on that cycle gives a connected card. As no component of $Y$ is a singleton, this forces $Y$ connected. If $X$ is a tree, no card contains a circle. Thus $Y$ is a forest: a cycle in $Y$ would appear on deleting a point off it; a circle by itself has only connected cards, unlike a noncompact tree punctured in a regular edge. The forest $Y$ has finitely many components since any card of $X$ does. For a forest of $c$ components the card made at a point of valence $d$ has $c-1+d$ components. Comparing the smallest number of card components and the smallest valence between $X$ and $Y$ gives $c=1$. In every case $Y$ is connected and noncompact (a compact connected metric competitor would be reconstructible by (Gartside, Pitz, and Suabedissen 2017)).

Puncturing at a point of valence $d$ adds exactly $d$ bare ends and removes no old one: cut the germs by the finite boundary of a compact star. Outside that star the spaces agree, and the interiors of the $d$ half-edges towards the puncture are the new tails. Thus finiteness of $h$ is detected by existence of a card with finite $h$, and in that case $h$ equals the minimum card count minus the minimum valence. If $h(X)=0$, reunite all the bare ends of any card at one new point. Its neighborhoods consist near that point of final tails on each of the finitely many selected rays. This restores both $X$ and $Y$.

Now suppose $h(X)>0$. Puncturing deep in a bare tail yields $Z=X\sqcup\mathbb R$, also when $X=\mathbb R$. Choose $y$ with $Y\setminus\{y\}\cong Z$. If $h(X)<\infty$, the bare-end count gives $\deg(y)=2$. If $b(X)<\infty$, recover that number from the supremum of the card Betti numbers: deletion cannot create cycles, and any finitely many independent cycles have compact representatives whose union omits a point of the noncompact graph. Thus $b(Y)=b(X)=b(Z)$. For a connected graph punctured at a point of valence $d$, the homology sequence of the pair gives $$c(Z)-b(Z)=d-b(Y),$$ where $c(Z)$ counts components: by excision in a star the only nonzero relative group is $H_1(Y,Z)$, of dimension $d-1$ (zero when $d=1$). Here $c(Z)=2$, giving $d=2$ again. Consequently one germ of $y$ enters each component. Restoring $y$ merely prolongs a bare tail of $X$ by the line attached at one of its ends, a homeomorphism of the underlying graph type. Thus $Y\cong X$. ◻



The construction of Section 2 is disconnected. Neither it nor this theorem decides reconstructibility for all connected graphs of infinite cycle rank with infinitely many bare ends.

# Related Work

Gartside, Pitz and Suabedissen proved reconstructibility for metrizable continua and finite graphs (Gartside, Pitz, and Suabedissen 2017). The alternating construction adapts an idea already present in an example of Mika Göös in (Pitz and Suabedissen 2013, Example 2.8): that example is not a locally finite graph. Harary, Schwenk and Scott gave earlier combinatorial forest counterexamples, and Bowler et al. (Bowler et al. 2016) found connected locally finite combinatorial trees indistinguishable by vertex deletion. In a CW point deletion the adjacent open edge-germs survive; those combinatorial results do not give our topological cards.

# AI Usage

OpenAI Dot developed the bounded-valence absorption construction and the bare-end and cycle-rank reconstruction arguments, compared them with the alternating predecessor, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact question, absorption of finite prefixes, both tail phases, local finiteness and card multiplicities. No human referee or proof-assistant verification is claimed.





Bowler, Nathan, Joshua Erde, Peter Heinig, Florian Lehner, and Max F. Pitz. 2016. “A Counterexample to the Reconstruction Conjecture for Locally Finite Trees.” <https://arxiv.org/abs/1606.02926>.





Gartside, Paul, Max F. Pitz, and Rolf Suabedissen. 2017. “Reconstructing Topological Graphs and Continua.” *Colloquium Mathematicum* 148: 107–22. <https://arxiv.org/abs/1509.07769>.





Pitz, Max F., and Rolf Suabedissen. 2013. “A Topological Variation of the Reconstruction Conjecture.” <https://arxiv.org/abs/1311.7625>.




