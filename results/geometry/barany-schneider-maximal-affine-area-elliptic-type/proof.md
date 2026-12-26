# Maximal affine surface area bodies inside polytopes are not of elliptic type (Bárány–Schneider, 2014)

Bárány's second question in [Schneider (2014), §1](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=2) asks if the maximizer of affine surface area inside any convex body is of elliptic type. The answer is negative in every dimension ≥3: no maximizer inside any full-dimensional polytope has a C² support with everywhere positive curvature matrix, whereas elliptic type implies this regularity by the classical positive-density Minkowski theorem.

## Proof
Let h be a maximizing C² support with uniformly positive Q_h = ∇²_Sh+hI, and set B = det(Q_h)^{−1/(n+1)} cof(Q_h). For every smooth φ supported away from the finite facet normals, h±εφ are support functions still contained in the polytope: Q remains positive and all facet inequalities are unchanged. Differentiating Ω(h)=∫det(Q_h)^{n/(n+1)} dσ implies that T(φ)=∫ B:Q_φ dσ vanishes on all such functions. Thus the distribution T has finite support.

Around each support point in a chart of dimension m=n−1≥2, cut off an arbitrary smooth test φ at radius δ. Its zeroth-, first-, and second-derivative L¹ norms are O(δ^m), O(δ^{m−1}), and O(δ^{m−2}). After expressing T in chart coordinates the coefficients are continuous; in m>2 all terms tend to zero, while in m=2 the second-order term tends to zero after subtracting the coefficient's constant value at the chart center, whose integral against a compactly supported second derivative is zero. Consequently T is identically zero, contradicting T(1)=∫tr B>0.

If a maximizer is of elliptic type, its positive continuous curvature density f has g=f^{−1/(n+1)} a positive support function. Hence g, and therefore f, are Lipschitz. Minkowski regularity for positive Hölder data gives a C^{2,α} support with positive Q, excluded by the theorem. The known planar affirmative result and Schneider's affirmative first-question theorem are not modified.

## AI Usage and Reviewers
OpenAI Dot independently developed the proof and drafted the note; a separate OpenAI Dot review checked the primary question, regularity, variation, and critical cutoff estimate. No Lean claim.