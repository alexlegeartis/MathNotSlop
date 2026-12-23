# The question

Write $\mathcal K(X)$ for the Vietoris hyperspace of nonempty compact subsets of $X$ and $\mathcal A_n(X)$ for its subspace of infinite sets with at most $n$ accumulation points. In a metrizable space $\mathcal A_1(X)=S_c(X)$ consists precisely of convergent sequences together with their unique limit point, regarded as sets. With $\mathbb I=\mathbb R\setminus\mathbb Q$, García-Ferreira and Ortiz-Castillo (García-Ferreira and Ortiz-Castillo 2015, Question 1.3) asked:

> Are $S_c(\mathbb I)$ and $S_c(\mathbb Q)$ homeomorphic?

Let $C=2^\omega$ be Cantor space, and $\mathrm{Fin}\subset C$ the eventually zero sequences, a homeomorphic copy of $\mathbb Q$. For a pointclass $\Gamma$, $D_{2n}(\Gamma)$ consists of unions $\bigcup_{j=1}^n(U_{2j}\setminus U_{2j-1})$ with $U_1\subseteq\cdots\subseteq U_{2n}$ in $\Gamma$. Completeness means that every set in the stated class on a zero-dimensional Polish space is its continuous preimage.



**Theorem 1**. *$\mathcal A_n(\mathrm{Fin})$ is $D_{2n}(\Pi^0_3)$-complete in $\mathcal K(C)$ for every finite $n\ge1$. In particular, $\mathcal A_1(\mathbb Q)$ and $\mathcal A_1(\mathbb I)$ are not homeomorphic.*



# When is the limit point rational?

For a binary array $x$, let $E$ be the condition that only finitely many rows of $x$ are empty. This is $\Sigma^0_3$-complete. For completeness, the condition $P$ that every row is finite is $\Pi^0_3$-complete (Kechris 1995, Exercise 23.1). To reduce its complement to $E$, introduce marker $s$ at stage $s$. Whenever a new $1$ in row $i$ is seen in the increasing input squares, reassign each active marker $j\ge i$ and enumerate its abandoned value. Give every new or reassigned marker the next unused integer. Output a $1$ in row $v$ at stage $s$ if value $v$ is abandoned then. All bits depend on finite input. If every row has finite support, every marker eventually retains a distinct value forever, giving infinitely many empty output rows. If row $i$ has infinite support, only indices $j<i$ can retain a value forever. Every integer is eventually assigned, so at most $i$ output rows are empty.



**Lemma 2**. *There is a continuous map $(x,z)\mapsto L(x,z)\in\mathcal K(C)$, for an array $x$ and a binary sequence $z$, with the following properties:*

- *If $z\in\mathrm{Fin}$, then $L(x,z)$ is a finite subset of $\mathrm{Fin}$.*

- *Otherwise $L(x,z)$ has a unique accumulation point $B$. Every other point belongs to $\mathrm{Fin}$, and $B\in\mathrm{Fin}$ if and only if $x\in E$.*





*Proof.* At stage $s$ list the $1$-positions of $z$ below $s$ as $t_0<\cdots<t_{r-1}$. In row $j<r$ of $x$, inspect the first $s$ entries. If no $1$ appears, put $b_j^s=1$ (one symbol); otherwise put $b_j^s=0^{k+1}$, where $k$ is the position of the first $1$, indexed from zero. Form the stage word $$w_s=(0^{t_0+1}b_0^s)\cdots(0^{t_{r-1}+1}b_{r-1}^s)\,1\,0^\infty.$$ Let $L$ be the closure of the union over $s$ of all finite prefixes of $w_s$ padded with zeros, including $w_s$ itself. If $z$ is finite, only finitely many rows are ever read and their inspected blocks eventually stop changing. Thus $L$ is finite. Otherwise $w_s$ converges to the infinite concatenation $B$ of the true blocks, which contains one $1$ per empty row. The terminal $1$ moves arbitrarily far out and eventually stays beyond any prescribed position, so the set of stage words is infinite. At each prefix length $d$, all sufficiently late stage words agree with $B$ for $d$ bits. Their truncations lie either in the $d$-cylinder of $B$ or among finitely many fixed padded prefixes of $B$. Earlier stages contribute a finite set. This leaves $B$ as the only accumulation point.

For continuity, fix a prefix length $d$. Take $N>d$ past the first $d$ hits of $z$, or past all hits if there are fewer; take it also past the first $1$ of each nonempty row of $x$ among the first $d$. Leave the $N$-bit control prefix and the $N\times N$ input square unchanged. Stages through $N$ are unchanged. In a later stage the first discrepancy from $w_N$ in the first $d$ bits can only come from a newly found row entry or a new control hit. In either case it replaces a $1$ by more than $d$ zeros: the new position is at least $N$. If there is no discrepancy, the prefix already occurs; if there is one, the altered prefix is the prefix of a padded truncation of $w_N$. The same holds for all further truncations. Thus the set of $d$-cylinders met by $L$ is fixed by the finite input. These tests give the Vietoris topology. ◻



Take $z$ identically $1$ in the lemma. The resulting $L_*(x)$ has one accumulation point, and $L_*(x)\subset\mathrm{Fin}$ exactly on $E$. Hence $\mathcal A_n(\mathrm{Fin})$ is not $\Pi^0_3$ in this compact completion for any finite $n$. Banakh, Krupski and Omiljanowski identify $\mathcal A_n(\mathbb I)$ with the absolute $\Pi^0_3$ space $\mathbb Q^\omega$ (Banakh, Krupski, and Omiljanowski 2021, Corollary 3.8). This already answers Question 1.3.

# Sharpness of the difference bounds

A $\Sigma^0_3$ condition $V$ is the union of pairwise disjoint $G_\delta$ sets: write $V=\bigcup_m G_m$, $G_m=\bigcap_k O_{mk}$ with open factors, and prescribe the first true $m$ and the first failed open factor in each $G_j$ for $j<m$. Each resulting piece is $G_\delta$. For each piece $H$ one can continuously produce a control row $z_H$ of infinite support exactly on $H$. Indeed, exhaust each open factor by increasing clopen sets; at stage $s$ record a $1$ whenever the largest witnessed initial segment of the first $s$ factors increases. Thus $V$ activates exactly one infinite control when true and none otherwise.



*Proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* The upper bound is (Banakh, Krupski, and Omiljanowski 2021, Theorem 2.1(6)). For the lower bound fix nested $\Pi^0_3$ sets $U_1,\ldots,U_{2n}$ in a zero-dimensional Polish source, and put $U_0=\varnothing$. Membership of $y$ in their alternating difference is equivalent to $$y\in U_{2n},\qquad
 y\notin U_{2j-1}\ \text{or}\ y\in U_{2j-2}
 \quad(1\le j\le n).$$ Choose continuous arrays $x_j(y)$ in $E$ exactly on the complement of $U_{2j-1}$. The root is $L_*(x_1)$, with sole accumulation point $B_1$ rational exactly when $y\notin U_1$. For each $2\le j\le n$, split the complement of $U_{2j-2}$ into disjoint witnesses as above. For each of its controls $z$ use a separate copy of the compactum $L(x_j,z)$. This group has no accumulation point within any individual copy when $y\in U_{2j-2}$; otherwise exactly one copy contributes one accumulation point, rational exactly when $y\notin U_{2j-1}$. Finally split the complement of $U_{2n}$ into such witnesses and take $n$ copies of $L(x_{\mathrm{good}},z)$ for each, using an array $x_{\mathrm{good}}$ without empty rows. These copies contribute $n$ rational accumulation points if $y\notin U_{2n}$ and none otherwise.

Here is a compact realization which adds no unintended accumulation points. Denote the countably many optional compacta by $L_b$, their labels $b$ distinct natural numbers, and let $w_b^*$ be the stage-$b$ word in the root. Write $e_b$ for the unit bit at $b$, and $\mathbf0=0^\infty$. In $C^3$ take the union of the root $L_*(x_1)\times\{\mathbf0\}^2$ with the sets $$\{w_b^*\}\times\{e_b\}\times\{0^b v:v\in L_b\}.$$ Each optional set is relatively clopen. As $b\to\infty$ these sets converge uniformly to the root limit $(B_1,\mathbf0,\mathbf0)$. This proves compactness and gives exactly the accumulation points counted above. At prefix length $d$, terms $b\ge d$ meet only cylinders already met by the root; the finitely many other terms vary continuously. Thus the union varies continuously. Its nonaccumulation points lie in $\mathrm{Fin}^3$. If $y\notin U_{2n}$ there are too many accumulation points. Otherwise there are at most $n$, all rational exactly when the displayed conditions hold. Interleaving bits identifies $(C^3,\mathrm{Fin}^3)$ with $(C,\mathrm{Fin})$ and completes the reduction. ◻



By strictness of the difference hierarchy (Kechris 1995, vol. 156, sec. 22) and absoluteness (Banakh, Krupski, and Omiljanowski 2021, Corollary 2.2), $\mathcal A_n(\mathbb Q)$ are pairwise nonhomeomorphic. More generally, suppose $X$ is $F_\sigma$ but not $G_\delta$ in a Polish space $Z$. The Hurewicz test (Kechris 1995, Theorem 21.18) gives an embedding $h:C\to Z$ with $h^{-1}(X)=\mathrm{Fin}$. The induced hyperspace embedding preserves accumulation points, so Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a> gives $D_{2n}(\Pi^0_3)$-hardness for $\mathcal A_n(X)$ in $\mathcal K(Z)$. The same upper bound (Banakh, Krupski, and Omiljanowski 2021, Theorem 2.1(6)) applies.

# Related work

Banakh, Krupski and Omiljanowski (Banakh, Krupski, and Omiljanowski 2021) identify the irrational model, prove the difference upper bounds and explicitly reduce the original problem to the absolute $F_{\sigma\delta}$ status of $\mathcal A_1(\mathbb Q)$. They also show that fixing the unique accumulation point in advance gives $\mathbb Q^\omega$ on both sides. The lower bound here uses precisely the freedom to move that point; it does not contradict the pointed classification.

# AI Usage

OpenAI Dot developed the padded-prefix construction, the control rows for independent limit points, and the reductions. It prepared this note and checked the original question against the published text.

# AI Reviewers

An independent OpenAI Dot review checked the marker reduction, finite-prefix continuity, disjoint witness partition, shrinking compact sets, and the exact count against the nested difference conditions. This is a mathematical argument, not a proof-assistant verification.





Banakh, Taras, Paweł Krupski, and Krzysztof Omiljanowski. 2021. “Hyperspaces of Countable Compacta.” <https://arxiv.org/abs/1908.02845>.





García-Ferreira, Salvador, and Yasser Fermán Ortiz-Castillo. 2015. “The Hyperspace of Convergent Sequences.” *Topology and Its Applications* 196: 795–804. <https://doi.org/10.1016/j.topol.2015.05.022>.





Kechris, Alexander S. 1995. *Classical Descriptive Set Theory*. Vol. 156. Graduate Texts in Mathematics. Springer. <https://doi.org/10.1007/978-1-4612-4190-4>.




