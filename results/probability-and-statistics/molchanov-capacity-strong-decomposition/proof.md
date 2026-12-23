# The question

Let $X$ be a random closed set in a locally compact second-countable Hausdorff space $E$, and fix a compact $L$. Write $H=\{X\cap L\ne\varnothing\}$ and for Borel test sets write $$T(A)=\mathbb P(X\cap A\ne\varnothing),\qquad
 T_L(A)=\mathbb P(H,\ X\cap A\ne\varnothing).$$ Borel hitting events can be interpreted in the completed probability space. Open Problem 5.11 in Molchanov’s book (Molchanov 2005, 75) asks about the strong decomposition of this pair of capacities and its Radon–Nikodym derivative. Since $T_L\le T$, absolute continuity relative to capacity-null sets is automatic.

We use the representation in Graf’s theorem as stated in (Molchanov 2005, Theorem 5.10 and equations (5.5)–(5.6)): a strong decomposition of this absolutely continuous pair exists precisely when the second capacity has a Radon–Nikodym representation by a nonnegative measurable function $f$, i.e. $$\label{eq:rep}
 T_L(A)=\int_0^\infty T(A\cap\{f\ge t\})\,dt
       =\mathbb E\sup_{x\in X\cap A}f(x),$$ where the empty supremum is zero. The equality of the integral and supremum follows by the layer-cake identity; using $>$ instead of $\ge$ does not alter the integral.

If this representation is initially imposed only on compact test sets, it extends to Borel sets by the inner regularity of hitting capacities (Molchanov 2005, Theorem 1.12). Indeed $T_L$ is the hitting capacity of $X$ killed on $H^c$. For a Borel $A$, approximate the decreasing threshold integral in <a href="#eq:rep" data-reference-type="eqref" data-reference="eq:rep">[eq:rep]</a> by finite nonnegative lower sums. At each of their finitely many thresholds choose a compact subset of $A\cap\{f\ge t\}$ approximating its hitting capacity from below. The union of these compact sets lies in $A$, realizes at least the corresponding approximated lower sum, and is covered by the assumed identity. Taking the supremum over sums gives equality. All statements below are in this standard capacity representation.

# The exact characterization



**Theorem 1**. *The pair $(T,T_L)$ admits a strong decomposition if and only if there is a deterministic Borel set $M\subset E$ such that $$X\subset M\quad\text{on }H,\qquad X\subset E\setminus M
 \quad\text{on }H^c$$ almost surely. In that case the Radon–Nikodym derivative is $\mathbf1_M$; any other representing derivative agrees with it modulo a $T$-null set.*





*Proof.* Suppose $f$ represents $T_L$. For every $\varepsilon>0$ put $A=\{f\ge1+\varepsilon\}$. From $T_L(A)\le T(A)$ and <a href="#eq:rep" data-reference-type="eqref" data-reference="eq:rep">[eq:rep]</a>, $$T(A)\ge T_L(A)\ge(1+\varepsilon)T(A),$$ so $T(A)=0$. By countably many values of $\varepsilon$, $f\le1$ at all points of $X$ almost surely.

Now $T_L(E)=T_L(L)=\mathbb P(H)$. Since $\sup_{X\cap L}f\le\sup_X f$ and their expected values are equal by <a href="#eq:rep" data-reference-type="eqref" data-reference="eq:rep">[eq:rep]</a>, they are equal almost surely. On $H^c$ the first supremum is zero, so $f=0$ everywhere on those realizations.

For $A=\{f\le1-\varepsilon\}$ with $0<\varepsilon<1$, the preceding property and <a href="#eq:rep" data-reference-type="eqref" data-reference="eq:rep">[eq:rep]</a> give $$T_L(A)=\mathbb E\sup_{X\cap A} f
 \le(1-\varepsilon)\mathbb P(H,\ X\cap A\ne\varnothing)
 =(1-\varepsilon)T_L(A).$$ Thus $T_L(A)=0$. Taking countably many $\varepsilon$ proves $f=1$ everywhere on $X$ on $H$, almost surely. Consequently $M=\{f=1\}$ is the required separator. Conversely if such a separator exists, the supremum of $\mathbf1_M$ on $X\cap A$ is exactly the indicator of $H\cap\{X\cap A\ne\varnothing\}$. Its expectation gives <a href="#eq:rep" data-reference-type="eqref" data-reference="eq:rep">[eq:rep]</a>.

If $f$ is any representing derivative, it agrees with $\mathbf1_M$ on all points of a random $X$ almost surely by the argument, so the set where they differ has zero hitting capacity. This gives the stated notion of uniqueness. ◻



# A minimal counterexample

Take two distinct points $a,b$ in a finite space and let $$X=\begin{cases}\{a,b\},&\text{probability }1/2,\\
                 \{b\},&\text{probability }1/2,\end{cases}
 \qquad L=\{a\}.$$ The point $b$ occurs both when $H$ holds and when it fails; no deterministic set can separate these realizations, so a strong decomposition fails. Alternatively the representation on singleton sets would force $f(a)=1$, $f(b)=1/2$, but then $\mathbb E\sup_X f=3/4\ne T_L(E)=1/2$. Thus the answer to the general existence question is negative even on a two-point space, while the theorem gives a full criterion.

# Related work

The capacity representation and inner regularity are used from Molchanov’s presentation of Graf’s result. The exact separating-set criterion and the explicit counterexample address the original Q5.11. The corresponding full chapter of the revised 2017 edition was not accessible; targeted searches located no exact later resolution. No claim is made for Q5.12 or absolute priority.

# AI Usage

OpenAI Dot mathematics research agent derived the separator characterization and the two-point counterexample. Coordinating OpenAI Dot checked the inequalities, representation scope and inner-regularity extension and drafted the proof.

# AI Reviewers

Separate coordinating AI review verified the original scope and mathematical argument. No human or formal proof-assistant verification claimed.





Molchanov, Ilya. 2005. *Theory of Random Sets*. Springer. <https://doi.org/10.1007/1-84628-150-4>.




