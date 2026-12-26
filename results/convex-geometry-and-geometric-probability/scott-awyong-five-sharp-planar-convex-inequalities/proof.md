# Proof overview and exact certificate

The five original conjectures from the [2000 source](https://www.emis.de/journals/JIPAM/images/016_99_JIPAM/016_99_www.pdf#page=11) are (2w²≤√3pr), (√3wR≤pr), ((p−2d)w≤2A), (wp≤9dr), and (3(w−2r)(p−2d)≤2A). All hold, with equality only at equilateral triangles when area is positive. The source lists the triangle symbol for 4.4; its sharp equality class is equilateral triangles.

1. Normalize the inradius to one. When (x=w>2), three positively spanning incircle contact normals enclose a tangent triangle. Its side-normalized parameters (y_i=1-a_i) satisfy (y_i≥(x−2)/x) and sum to one. Therefore (x≤3), and equality forces the equilateral triangle.
2. Rotate unit circumradius vectors of the contact triangle to give dual unit edge differences proportional to the contact normals; dot against the three far-support points of the body. This gives (p≥(x−1)P_T/R_T). Heron's expression for the shape factor is minimized at two equal lower-bound values. Together with Cauchy's lower perimeter estimate it proves Conjecture 4.1.
3. For (x>11/4), the circumscribed contact triangle is acute. The chosen far-support triangle controls its perimeter-to-diameter excess via normalized altitude deficits. On each vertex's normal cone the homogeneous concave support deficit has an integrated lower bound from sine interpolation at both incident edge directions. Summing gives (P_T−p≥2(√2−1)\sum_i(Sa_i−d)_+). Combined with the altitude-deficit estimate this establishes the stronger inequality (p(w−r)≤2dw), yielding Conjectures 4.3–4.5.
4. For Conjecture 4.2, use the longest side (uR) of an acute circumcontact triangle, or the antipodal contact segment. Write (s=√(1−u²/4)) and (k=w/R). Two known inball bounds control k. Integrating width deficit near the base normal and using the contact chord gives two explicit lower envelopes for p/R. The tails (x≤2.30), (x≥2.94), and (k≥1.5) are analytic. In the compact middle, 3,200 boxes cover all x,s; exact BigInt enclosures certify that one of the lower envelopes exceeds √3x in every box, with minimum margin 6698/10⁶. Reproduce with `node verify.js`. All interval arithmetic is directed and integer-only, as detailed in the full proof, which contains the complete certificate. No sampling or polygon discretization is used.
5. The only possible positive-area equality is x=3, where the three far-support points force the equilateral triangle.

[Full proof](note.pdf) · [LaTeX source](note.tex) · [Certificate](verify.js)

Classical Cauchy, Heron, inball area/triple inequalities and the Scott (1979) and Hernández Cifre–Segura Gomis (2000) bounds are credited in the proof. Only five exact original 2000 questions are claimed; Conjectures 4.6 and 4.7 are excluded. Independently mathematically reviewed by OpenAI Dot; no human verification or Lean claim.

## Related Work
Scott (1979) proves several different inequalities with (w−2r); Hernández Cifre and Segura Gomis (2000) supply the known sharp (w,R,r) bounds. The 2001 complete diagram already implies 4.7. The present work proves exactly the five original conjectures 4.1–4.5; 4.6 was previously handled separately.
