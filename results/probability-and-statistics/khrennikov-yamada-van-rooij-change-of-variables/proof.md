# Change of variables without continuity in non-Archimedean integration

Original exact question: Khrennikov–Yamada–van Rooij (1999), Theorem 2.4 and open problem p. 27, [primary PDF](https://www.numdam.org/item/AMBP_1999__6_1_21_0.pdf#page=8); repeated in Khrennikov, Interpretations of Probability (2009), Ch.4 §4. The question asks to weaken continuity of the integrand in the change-of-variables theorem. It is not necessary at all, given the original integrable-pullback hypothesis.

Let X,Y have separating covering rings R_X,R_Y, μ a measure over a complete non-Archimedean valued field, φ measurable, ν=φ_*μ, and N_μ the paper's pointwise measure weight. The weighted norm is sup_x |F(x)|N_μ(x), integrability means approximation by ring step functions. Theorem 2.1 ensures A∩{N_μ≥ε} is compact in the stronger measure-ring topology and hence in the original topology for every A in R_X. Lemma 2.2 ensures ν is a measure.

Define M(y)=sup_{φ(x)=y}N_μ(x), with empty supremum zero. If ε>M(y), choose a ring neighborhood B₀ of y. K=φ⁻¹(B₀)∩{N_μ≥ε} is compact. Its image is compact closed, omits y, and hence there is a ring neighborhood B contained in B₀ minus φ(K). Thus N_ν(y)≤‖B‖_ν≤‖φ⁻¹(B)‖_μ=sup_{φ⁻¹(B)}N_μ≤ε. This bounds N_ν≤M, hence ‖h‖_ν≤‖h∘φ‖_μ for arbitrary h.

For F=f∘φ integrable and ε>0 choose ring-step s with ‖F−s‖_μ<ε/2. D={|s|N_μ≥ε} is compact by partitioning the nonzero ring support. Choose B₀ in R_Y covering φ(D). For each y in φ(D) put c=f(y); K_c={x in φ⁻¹B₀: |s(x)−c|N_μ(x)≥ε} is compact by partitioning φ⁻¹B₀ into the finite step cells including zero remainder. The fiber over y misses K_c, since F=c there. Pick C_y in R_Y containing y inside B₀ minus φ(K_c). On its pullback the weighted difference |s−c|N_μ<ε, and by ultrametricity |F−c|N_μ<ε. Finitely many such C_y cover φ(D). Disjointify them by successive differences; define g by their corresponding constants and zero outside. On their pullbacks the approximation holds, while outside their union x∉D, so |F|N_μ<ε by ultrametricity. Consequently ‖F−g∘φ‖_μ≤ε and ‖f−g‖_ν≤ε. Hence f is integrable and the step integral identity passes to the limit.

If φ=id on Z_p with Dirac measure at zero and f the singleton indicator, f is discontinuous in the original topology yet integrable. No reverse integrability implication is claimed.

Priority: exact title, DOI and source checked against current MathNotSlop catalogue and official Left to Solve, no exact match found. Original 1999 source and 2009 repeat explicitly credited.

## AI Usage
OpenAI Dot selected the original problem, derived compact-fiber domination and step-function descent.

## AI Reviewers
Root independently checked the original definitions, compactness theorem, all approximation and topology steps, and the discontinuous example. No human or formal verification claimed.
