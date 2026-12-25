# The sharp Sobolev product inequality of Duc and Nhan (2011)

Define E_{a,b}(f)=∫(aᵖ|f′|ᵖ+bᵖ|f|ᵖ) for real absolutely continuous f of finite energy, p>1, a,b>0. For m factors a_i,b_i, set r_i=b_i/a_i, R=Σr_i, a=∏a_i, b=aR, S=R/∏r_i. Conjecture 1.3 (p.192) of [Duc and Nhan](https://doi.org/10.2996/kmj/1309829546) proposes sharp constant S^(p−1)[((2p−2)/p)^(p−1)/2]^(m−1) in E_{a,b}(∏f_i)≤C∏E_i(f_i).

**Theorem.** Actual sharp C=S^(p−1)[(p−1)^((p−1)/p)/2]^(m−1). For m≥2 and nonzero factors equality iff f_i(x)=C_i exp(−(p−1)^(-1/p) r_i |x−y|) with common y and nonzero real C_i.

**Proof.** Normalize each energy to one. Write e_i=a_iᵖ|f_i′|ᵖ+b_iᵖ|f_i|ᵖ, u_i=a_i b_i^(p−1)|f_i|ᵖ, F_i(x)=∫_{−∞}^x e_i. Let c=(p−1)^((p−1)/p). Maximizing pt/(1+tᵖ) yields |u_i′|≤ce_i, with equality at t=(p−1)^(-1/p). Integrability makes u_i vanish at both infinities, so u_i≤c min(F_i,1−F_i).

On common nonzeros, set w_i=r_i/R and v_i=f_i′/(r_i f_i). Convexity gives product energy density bᵖ∏|f_i|ᵖ(1+|Σw_iv_i|ᵖ)≤bᵖ∏|f_i|ᵖΣw_i(1+|v_i|ᵖ)=S^(p−1)Σ_i e_i∏_{j≠i}u_j. This continues algebraically to zeros.

Draw intervals [L_i,U_i] independently with L_i from lower median half of e_i and U_i from upper half, normalized. Inclusion probability is 2min(F_i,1−F_i), and sum endpoint density is 2e_i. With ties null, exactly two endpoints belong to every other interval if their common intersection is nonempty and none otherwise. Thus ∫Σe_i∏_{j≠i}min(F_j,1−F_j)≤2^(1−m), proving the estimate. Common-center exponentials attain equality: scalar inequality saturated, weighted logarithmic derivatives agree, and median intervals all contain y.

For nonzero extremizers, the common positivity set J is nonempty open. Every factor u_j and energy e_j is positive a.e. on each component. Equality of the integrated nonnegative gaps forces all scalar inequalities to be equality there (choose summand j≠i). Differentiating gives |f_i′|=(p−1)^(-1/p)r_i|f_i| a.e. there, so log|f_i| has bounded derivative, excluding finite endpoints where any factor vanishes. Hence J=R. Each F_i has unique median y_i and equality gives exponential profile centered there. Strict convexity forces all weighted logarithmic derivatives to coincide and therefore all medians coincide. Finally c/((2p−2)/p)^(p−1)=(p/(2c))^(p−1)<1 for p≠2 by the binary entropy bound. QED.

**AI Usage.** OpenAI Dot developed scalar bound, interval lemma and equality proof.

**AI Reviewers.** Separate OpenAI Dot review checked original question and proof. No human or formal verification claimed.
