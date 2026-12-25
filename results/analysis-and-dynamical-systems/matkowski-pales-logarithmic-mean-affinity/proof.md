# Logarithmic-mean homomorphisms without regularity

Original questions: [Matkowski (2003), p.226, Problems 1–4](https://www.impan.pl/shop/publication/transaction/download/product/87069#page=10) and [Páles (2004), Problem 1, p.73](https://journals.us.edu.pl/index.php/AMSIL/article/download/14092/10811/40161#page=9). The first source asks about extension from intervals, continuous interval solutions, discontinuous global solutions, and arbitrary global solutions. The second repeats the discontinuity question and asks independently whether mean convexity and affinity localize.

**Theorem.** Every positive logarithmic-mean affine function on an interval is constant or f(x)=cx with c>0. Extension exists (unique on a nondegenerate interval), no discontinuous solution exists, and local affinity implies global affinity. Local logarithmic-mean convexity need not imply global convexity. The established continuous-at-one-point global theorem in Matkowski (2003), and broader continuous mean result in Matkowski (2003/04, Real Analysis Exchange 29), are prior.

## Proof
The logarithmic mean is L(x,c)=∫₀¹ x^t c^(1−t) dt with strictly positive partial derivatives. Write T_c(x)=L(x,c), and U_(c,s)=T_c⁻¹ T_(c+s) locally inside the input interval. Homomorphism f intertwines this transformation with the strictly increasing analogous target transformation, because T_f(c)(f(U_(c,s)(x)))=T_f(c+s)(f(x)). This works without continuity; it preserves the comparison sign of values at any pair and also under inverse transformations.

At s=0 the local velocity equals V(x/c), where V(t)=(t−1−ln t)/(ln t−1+1/t), analytically extended at 1. For a<b the ratio V(b/c)/V(a/c) is analytic nonconstant: as c→∞ it tends b/a, whereas at c=a it is V(b/a)<b/a by (r+1)ln r>2(r−1). Thus choose two c,d inside the interval whose ratios differ. The two-parameter composition acting on an ordered pair has nonsingular derivative at zero. The inverse function theorem makes every pair orbit open. Connectedness of the ordered-pair region gives a single orbit, so comparison sign is constant and f constant or strictly monotone.

A monotone f has countably many discontinuities. At any interior y choose c near y such that z=T_c⁻¹(y) is a continuity point: z varies strictly monotonically with c. Then f(w)=L(f(T_c⁻¹(w)),f(c)) proves continuity at y. Smoothness follows by integrating the homomorphism equation against a fixed nonnegative nonzero compactly supported smooth weight χ(y); H(x)=∫f(L(x,y))χ(y)dy becomes smooth by the change of variable z=L(x,y), yielding a smooth compact kernel. The other side is K(f(x)) with K(t)=∫L(t,f(y))χ(y)dy smooth and K′>0. Hence f is smooth.

Symmetric expansion at x±h gives f″/2+f′/(3x)−f′²/(3f)=0. For g(t)=f(t³)^(1/3) this equals g²g″/(6t⁴), so g(t)=αt+β. The conjugated mean N(u,v)=L(u³,v³)^(1/3) has expansion N(t−h,t+h)=t−h⁴/(15t³)+O(h⁶). Comparing fourth-order terms in its homomorphism identity gives α/t³=α⁴/(αt+β)³. Thus α=0 or α>0, β=0. Endpoints follow by strict monotonicity of the target mean, and singleton extension is possible. Local solutions agree on overlaps and glue.

For local convexity, choose f(x)=exp(−3x^(1/3)). Then g=e^(−t) and the symmetric second-order coefficient is strictly positive uniformly in a small neighborhood around each point, proving local convexity. Yet for y=1 and x↓0, f(L(x,1))→1 > L(1,e⁻³), so the inequality fails globally.

## Analytic symmetric companion
Let M be real analytic, symmetric, positively homogeneous, with strictly positive partial derivatives. If M is not a power mean, all its positive affine functions on intervals are constants or scalings. Write ℓ(t)=M(t,1), V=ℓ/ℓ′−t, v(s)=ln V(e^s). If v′ constant, symmetry and integration of ℓ′/ℓ=1/(t+V) give a power mean. Otherwise the closed period subgroup of v′ is discrete or zero. Restrict ordered pairs to log(b/a) less than the first possible positive period; their c-velocity ratios vary analytically and the same open-orbit proof applies in the connected logarithmic band. Multiplicative subdivision gives monotonicity everywhere. Continuity and smoothness transfer as above.

Set q=1+2c₂ where M(t−h,t+h)=t+c₂ h²/t+… . Conjugation by t↦t^q (q≠0) or log (q=0) eliminates the quadratic coefficient. The transformed solution g is affine. The transformed mean is homogeneous (q≠0) or translation invariant (q=0), and analytic, and cannot be arithmetic unless M was power. Its first nonzero symmetric higher term of order 2m≥4 has coefficient c/t^(2m−1) or constant c, respectively. Matching terms for g=at+b gives a/t^(2m−1)=a^(2m)/(at+b)^(2m−1) or a=a^(2m), forcing constant or scaling after conjugation. No claim for nonsymmetric or nonanalytic means is made here.

## AI Usage
OpenAI Dot selected and screened the historical questions, developed the ordered-pair mechanism, expansions and local convexity example.

## AI Reviewers
Root independently checked the original questions, regularity proof, Taylor expansions, and analytical symmetric companion. Earlier global continuous results are credited. No human peer review or formal verification claimed.
