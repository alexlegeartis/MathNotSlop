# Original question

Section 3.5 of the preprint of Błaszczyszyn and Yogeshwaran (Błaszczyszyn and Yogeshwaran 2009) compares two orders on positive Radon measures on a locally compact second-countable Hausdorff space. The first, denoted $\le_{\mathrm{dcx}}$, compares the vectors of masses of all finite families of bounded Borel sets against directionally convex functions on Euclidean space. The second compares all measurable directionally convex functionals of the random measures (when the expectations exist). Of the reverse implication from the finite-dimensional order, the authors write:

> existence of a counterexample to the converse looks plausible, though we failed in our attempts to construct one.

*[Błaszczyszyn–Yogeshwaran (2008), §3.5.](https://arxiv.org/pdf/0806.3180v1#page=13)* We use finite measures on a compact metric space $K$. A real map $F$ on positive measures is directionally convex if $$F(\mu+\nu)+F(\mu+\xi)
   \le F(\mu)+F(\mu+\nu+\xi)$$ for all positive $\mu,\nu,\xi$.

# Counterexample



**Theorem 1**. *There are finite random positive measures $X\le_{\mathrm{dcx}}Y$ and a Borel, total-variation Lipschitz linear functional $L$ with $\mathbb E L(X)>\mathbb E L(Y)$.*





*Proof.* Let $K=[0,1]$, let $\alpha$ be Lebesgue probability measure, and let $Y$ be a Poisson point measure with intensity $\alpha$. Set $X=\alpha$ deterministically. The finite-dimensional comparison is the deterministic-versus-Poisson comparison credited in (Błaszczyszyn and Yogeshwaran 2009, Remark 3.1). For completeness, partition any given finite collection of Borel sets into disjoint cells and express the vector of masses by a nonnegative linear map of the cell masses. Directional convexity is preserved by such a map. The cell counts of $Y$ are independent Poisson variables with means equal to the corresponding deterministic masses. Apply one-coordinate Jensen successively, using separate convexity; this proves the comparison whenever the expectations exist.

For a finite positive measure define $$L(\mu)=\mu(K)-\sum_{x\in K}\mu(\{x\}).$$ The sum is over the countably many atoms with positive mass. This is the mass of the nonatomic part. It is additive and positively homogeneous, hence both $L$ and $-L$ are directionally convex. The projection onto the nonatomic part of a signed measure has total-variation norm at most one; consequently $L$ is Lipschitz in total variation.

It is Borel measurable in the weak topology: the map $(x,\mu)\mapsto\mu(\{x\})$ is the pointwise decreasing limit of the jointly continuous maps $\int_K(1-nd(x,y))_+\,d\mu(y)$. The integral of the bounded Borel function $\mathbf1_{\{\mu(\{x\})=0\}}$ with respect to the Borel kernel $\mu(dx)$ is Borel and equals $L(\mu)$. Finally $L(\alpha)=1$, while the finite Poisson point measure is purely atomic almost surely, so $L(Y)=0$. ◻



# Linear functionals



**Theorem 2**. *On a compact metric $K$, let $L$ be a finite-valued Borel additive positively homogeneous map on the cone of finite positive measures. The inequalities for $L$ and $-L$ hold for every finite-dimensional directionally convex comparison with integrable total masses if and only if $$L(\mu)=\int_K k(x)\,d\mu(x)$$ for some bounded Borel function $k$.*





*Proof.* Extend $L$ linearly to finite signed measures by the Jordan decomposition. This is a well-defined linear map, Borel for the total-variation norm: the Jordan maps are norm-continuous and norm convergence implies weak convergence of positive measures. A Borel linear map from a Banach space to $\mathbb R$ is continuous by the Baire category theorem. Thus $L$ is bounded in total-variation norm and $k(x)=L(\delta_x)$ is bounded Borel. For every fixed positive $\mu$, apply the deterministic-versus-Poisson comparison of the previous proof, with intensity $\mu$, to $L$ and $-L$. All expected total masses are finite. Equality gives $L(\mu)=\mathbb E\sum_{x\in\Pi_\mu} k(x)=\int k\,d\mu$. Conversely the two random measures have equal mean measures by the original finite-dimensional comparisons applied to linear functions of either sign, so all bounded Borel integral functionals agree in expectation. ◻



# A weak-continuity repair



**Theorem 3**. *Suppose $X,Y$ are random finite positive measures on compact metric $K$, each of total mass at most a fixed $M$ almost surely. The finite-dimensional order is equivalent to the comparison against every finite real weakly continuous directionally convex functional $F$.*





*Proof.* For the forward implication, take a finite Borel partition into cells of diameter at most $1/n$ and replace each cell’s mass by a point mass at a representative of that cell. The resulting measures $Q_n\mu$ converge weakly to $\mu$, with total mass unchanged. The function of the nonnegative cell masses $f(z)=F(\sum_i z_i\delta_{x_i})$ is continuous and directionally convex. To justify application of the Euclidean order even for tests defined only on the nonnegative orthant, first replace $z$ by $(1-\varepsilon)z+\varepsilon\mathbf1/m$, where $m$ is the number of cells and $0<\varepsilon<1$. Its coordinate slopes are bounded below throughout that orthant: each coordinate’s secant slopes at the strictly interior base vector bound all subsequent increments, by directional convexity. Adding a sufficiently large multiple of $\sum_i z_i$ therefore makes the shifted test increasing. Composing it with each coordinate’s positive part preserves directional convexity, using the separate-convexity and increasing-differences characterization. Subtract the same linear function on all of Euclidean space. The global directionally convex test agrees with the shifted original on nonnegative inputs. Apply the finite-dimensional comparison, then let $\varepsilon\downarrow0$ by continuity and boundedness on the compact mass sublevel. This gives $\mathbb EF(Q_nX)\le\mathbb EF(Q_nY)$. Let $n\to\infty$, again by continuity and dominated convergence.

For the reverse implication, bounded continuous linear tests of either sign give equality of the mean measures. Approximate the indicators of any finite list of Borel sets by continuous functions valued in $[0,1]$ in $L^1$ of that common finite mean measure. Their random integrals converge in probability to the Borel-set masses. Compose these integral vectors with any finite Euclidean directionally convex function: the composition is weakly continuous and directionally convex because the weights are nonnegative. A finite Euclidean directionally convex function is continuous, so the bounded-mass assumption gives convergence of expectations, proving the finite-dimensional comparison. ◻



The forward argument also applies to unbounded masses when the envelope $H_F(r)=\sup_{\mu(K)\le r}|F(\mu)|$ has integrable values at both random total masses. In the shifted argument, mass is at most the maximum of the original mass and one. No universal assertion for merely Borel functionals follows from this repair.

# Related work

The deterministic versus Poisson order and finite-dimensional directionally convex order are due to the original literature, as credited by (Błaszczyszyn and Yogeshwaran 2009). The new point is the atomless-part functional separating the two orders; the compactness argument explains why the same obstruction cannot occur for weakly continuous tests in the stated setting.

# AI Usage

An OpenAI Dot mathematics research agent found the nonatomic-mass counterexample and developed the regularity criteria. The coordinating OpenAI Dot drafted this note from the reported proof, including the measurability, linear representation and bounded-mass arguments.

# AI Reviewers

Separate coordinating AI mathematical review checked the original question, exact comparison, measurability and scope. No human or formal proof-assistant verification is claimed.





Błaszczyszyn, Bartłomiej, and D. Yogeshwaran. 2009. “Directionally Convex Ordering of Random Measures, Shot Noise Fields, and Some Applications to Wireless Communications.” *Advances in Applied Probability* 41: 623–46. <https://doi.org/10.1239/aap/1253281057>.




