# Sharp reverse power inequalities

Ngô (2007), (11)–(12), proposes ∫₀¹ t^α f^β ≤ 1/(α+β+1) under F(x)=∫₀ˣf≤x²/2, f continuous nonnegative, and argues for α+β>1. This prediction is false. The exact supremum for positive α,β, with p=α+β, is:

- For 0<β<1 and p≤1: 1/(p+1), attained by f=t.
- For 0<β<1 and p>1: 2^(−β)(q+1)^(β−1), q=α/(1−β)>1, attained uniquely by f=(q+1)t^q/2.
- For β=1 and α>0: 1/2, approached by continuous bumps near 1.
- For β>1: infinity.

For the first case the concavity tangent gives t^α f^β≤t^p+βt^{p−1}(f−t), and the latter correction integrates to a nonpositive number by nonincreasing weight and prefix domination. For the second, Hölder gives the stated constant from total mass≤1/2; the optimizer's prefix t^(q+1)/2 is admissible. Since it differs from t, the proposed inequality fails strictly. For β=1 and α>0, t^α≤1 and a shrinking bump of mass (1−δ)^2/2 supported on [1−δ,1] attains the limiting bound. For β>1 such bumps yield divergence. For real α, p>−1 the first two formulas still hold; β=1 α≤0 has supremum 1/(α+2); β=0 trivial; β<0 use f=εt.

General positive continuous w, nonnegative continuous g, 0<β<1: maximize ∫wf^β under ∫₀ˣf≤∫₀ˣg. Set v=w^{1/(1−β)}, u(t)=∫₀ᵗv, G(u)=∫₀^{t(u)}g, H greatest convex minorant of G on [0,u(1)]. The transformed objective is ∫z^β, z=f/v; increasing rearrangement z↑ preserves objective, decreases every prefix, and gives a convex primitive Z≤H. Write h=H'≥0. Concavity tangent at h+ε gives ∫z^β≤∫(h+ε)^β+β∫(h+ε)^{β−1}(z↑−h−ε). Last term ≤0 by weighted prefix domination. Let ε↓0; h feasible, f*=v h∘u unique. Since G is C¹ Lipschitz the minorant is affine on noncontact intervals and one-sided derivatives coincide with G' at every interior contact; the slope is bounded and continuous up to one-sided limits at endpoints. Thus this optimum is attained continuously.

Equation (15) separate proposed weighted constraint is false, and the exact universal cone of nonnegative continuous weights preserving prefix order is nonincreasing. Sufficiency is classical Stieltjes integration by parts, necessity is a two-disjoint-bump test. This latter classical implication is not a new independent theorem. The forward 2006–2007 questions are not claimed.

Research led by OpenAI Dot (Astra 6.2). Independent root mathematical review passed. No external or formal verification.
