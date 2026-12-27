# A counterexample to higher iterated Turán inequalities for multiplier sequences

Csordas–Dimitrov, *Conjectures and theorems in the theory of entire functions*, Numerical Algorithms 25 (2000), [Problem 3.1](https://www.dcce.ibilce.unesp.br/~dimitrov/zeros/papers/p0007.pdf#page=10), asks whether all iterated Turán inequalities hold for every nonnegative multiplier sequence. Brändén's [Problem 8.1](https://arxiv.org/pdf/0909.1927#page=13) is the equivalent version with a forward shift of the indices.

Set T_0(k)=γ_k and T_r(k)=T_{r−1}(k)^2−T_{r−1}(k−1)T_{r−1}(k+1), for k≥r. The question is whether T_r(k)≥0 for all k≥r≥2.

**Counterexample.** The strictly positive multiplier sequence given by the exponential generating function φ(x)=e^x(x+1)^2(x+22)^3 has T_5(5)<0.

The polynomials (1+x/m)^m(x+1)^2(x+22)^3 converge locally uniformly to φ, and have only negative real zeros and nonnegative coefficients. By the Pólya–Schur theorem φ is the exponential generating function of a nonnegative multiplier sequence. Every γ_k is positive. Writing (x+1)^2(x+22)^3=Σ_{j=0}^5 p_j x^j gives p=(10648,22748,13618,1585,68,1). Thus γ_k=Σ_j p_j(k)_j, with (k)_j=k(k−1)…(k−j+1), and zero when j>k.

The eleven coefficients required to evaluate T_5(5) are [10648,33396,83380,170110,304728,500128,771076,1134330,1608760,2215468,2977908]. Apply the integer recurrence four times (discarding endpoints each time). It gives T_4(4)>21687·10^68, 0<T_4(5)<34767·10^69, T_4(6)>55941·10^70. Since 34767²=1208744289<1213192467=21687·55941, T_5(5)<0. All comparisons follow by exact integer arithmetic from the displayed recurrence.

Replacing e^x by (1+x/m)^m yields a finite positive-coefficient polynomial example for every sufficiently large m, by continuity of the finite formula and strictness. No claim about minimal iteration or polynomial degree. This does not challenge Brändén's ordinary-coefficient theorem, or address his different Problem 8.2 or eventual-shift questions.

AI Usage: Research led by OpenAI Dot (Astra 6.2). Independent root mathematical review and exact integer replay passed. No external or formal verification.
