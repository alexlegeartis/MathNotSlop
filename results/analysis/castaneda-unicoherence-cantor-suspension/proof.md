# Two questions, one suspension

A metric continuum is a nonempty compact connected metric space. It is *unicoherent* if, whenever it is covered by two subcontinua, their intersection is connected. It is *hereditarily unicoherent* if every subcontinuum is unicoherent, and *indecomposable* if two proper subcontinua never cover it. Write $F_2(X)$ for the space of nonempty subsets of $X$ of cardinality at most two, with the Hausdorff topology. It is the quotient of $X^2$ by coordinate interchange; a diagonal pair represents a singleton.

Castañeda used two concentric circles and a spiral between them to construct a unicoherent continuum whose symmetric square is not unicoherent. Could the continuum instead be indecomposable? Could it be hereditarily unicoherent? These are Problems 1 and 2 in his paper (Castañeda 1998, 66), later Problems 32 and 33 in Illanes’s list (Illanes 2007, 284). The example below answers both questions affirmatively. The third problem in the original list, due to J. J. Charatonik, adds hereditary decomposability to hereditary unicoherence. In that case the answer is negative (Castañeda-Alvarado and Sánchez-Martínez 2013, Corollary 4.6).

Let $T:C\to C$ be a minimal topologically weakly mixing homeomorphism of a Cantor set. Thus every $T$-orbit is dense and $T\times T$ is topologically transitive. Such systems exist: for instance, the mixing strictly ergodic subshift of positive entropy used in the proof of Theorem 1.3 of (Boroński, Clark, and Oprocha 2023) is an infinite minimal subshift and hence is a Cantor space. On the suspension $$X=(C\times\mathbb R)/\bigl((c,t+1)\sim(Tc,t)\bigr),$$ write $\phi_s[c,t]=[c,t+s]$ and $p([c,t])=t\bmod 1\in\mathbb T=\mathbb R/\mathbb Z$.



**Theorem 1**. *The continuum $X$ is indecomposable and hereditarily unicoherent. The map $$\Theta:F_2(X)\longrightarrow\mathbb T,\qquad
 \Theta(\{x,y\})=p(x)+p(y)$$ has connected fibers, with $\Theta(\{x\})=2p(x)$. In particular, $F_2(X)$ is not unicoherent.*





*Proof.* The suspension is compact metrizable. Each flow orbit is connected and dense, so $X$ is connected. Recall why every proper nondegenerate subcontinuum $K$ is an arc (Boroński, Clark, and Oprocha 2023, Proposition 3.3). In the complement of $K$ choose a nonempty clopen transverse section $U$, at height zero after a time translation. The first return time of $T$ to $U$ takes finitely many positive integer values and is locally constant: its level sets $U_j$ are clopen and every orbit returns by minimality. Removing this section presents its complement as the disjoint union of the open towers $U_j\times(0,j)$, via $(c,s)\mapsto[c,s]$. Indeed, each point has a unique previous visit to the section, and the clopen return partition gives local inverse charts. Connectedness puts $K$ in a single tower and in one fiber over $U_j$, so it is a compact interval in one orbit. Such a segment has empty interior: it meets a transversal at any fixed circle coordinate only finitely often, whereas every open flow box meets one such transversal in a Cantor open set. Thus no two proper subcontinua cover $X$. Indecomposability implies unicoherence of $X$ itself; its proper subcontinua are arcs or points and hence are unicoherent as well.

Fix $a\in[0,1)$. In the ordered square, the fiber $$Y_a=\{(x,y):p(x)+p(y)=a\bmod 1\}$$ is the suspension of $T\times T^{-1}$: a return section is $\{([c,0],[d,a]):c,d\in C\}$, and the flow moves the first point forward and the second backward. More explicitly the map $$(c,d,s)\longmapsto([c,s],[d,a-s])\qquad (0\le s\le1)$$ identifies $(c,d,1)$ with $(Tc,T^{-1}d,0)$ and is otherwise one-to-one on $0\le s<1$. Every pair in $Y_a$ has this form. Compactness gives the asserted homeomorphism.

The map $T\times T^{-1}$ is transitive. To send a point from $U_1\times U_2$ into $V_1\times V_2$, choose $n$ such that $T^nU_1$ meets $V_1$ and $T^nV_2$ meets $U_2$; weak mixing supplies the same $n$ for both conditions. This transitive map on a compact metric space has a dense orbit, whose suspension is a connected dense subset of $Y_a$. Thus $Y_a$ is connected. Its image under the interchange quotient is precisely $\Theta^{-1}(a)$, so all fibers of the continuous surjection $\Theta$ are connected.

Let $I,J$ be the two closed semicircles bounded by $0$ and $1/2$. Their inverse images are subcontinua: a separation of either compact inverse image would project to disjoint closed sets covering a connected semicircle, since no fiber can meet both parts. These two subcontinua cover $F_2(X)$ and intersect in the disjoint nonempty compact sets $\Theta^{-1}(0)$ and $\Theta^{-1}(1/2)$. This intersection is disconnected. ◻



The semicircle test follows Castañeda’s use of the product of two angular coordinates (Castañeda 1998, Example 2.1). Here weak mixing makes each fiber connected despite reversing time in the second coordinate. The ambient continuum is not hereditarily decomposable, so it does not contradict the $\lambda$-dendroid theorem (Castañeda-Alvarado and Sánchez-Martínez 2013).

#### AI Usage.

OpenAI Dot developed the counter-moving suspension argument and checked it against the original questions, the suspension theorem and the $\lambda$-dendroid result.

#### AI Reviewers.

An independent OpenAI Dot review checked both historical questions, the existence of the minimal subshift, the return towers, the opposite-time fiber identification and the disconnected semicircle intersection. No formal verification is claimed.





Boroński, Jan P., Alex Clark, and Piotr Oprocha. 2023. “New Exotic Minimal Sets from Pseudo-Suspensions of Cantor Systems.” *Journal of Dynamics and Differential Equations* 35: 1175–1201. <https://doi.org/10.1007/s10884-021-10069-3>.





Castañeda, Enrique. 1998. “A Unicoherent Continuum Whose Second Symmetric Product Is Not Unicoherent.” *Topology Proceedings* 23: 61–67. <https://topology.nipissingu.ca/tp/reprints/v23/tp23105.pdf>.





Castañeda-Alvarado, Enrique, and J. Sánchez-Martínez. 2013. “On the Unicoherence of $F_n(X)$ and $SF_m^n(X)$ of Continua.” *Topology Proceedings* 42: 309–26. <https://topology.nipissingu.ca/tp/reprints/v42/tp42023.pdf>.





Illanes, Alejandro. 2007. “Hyperspaces of Continua.” In *Open Problems in Topology II*, edited by Elliott Pearl. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50032-6>.




