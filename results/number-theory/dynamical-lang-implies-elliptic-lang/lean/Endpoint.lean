import Main

namespace DynamicalLang
set_option linter.style.haveILetI false
open Height Filter

/--
The classical inputs over one number field, including the short-model
classification, one-step projective height bounds, and local minimal model facts.
The field and its splitting extension can vary with the point.
-/
structure PointPacket (F : Type*) [Field F] (degree : F → ℕ) (D : ℕ) (height : F → ℝ)
    (read : F × F × F → ℝ) (H J C δ : ℝ) where
  K : Type
  L : Type
  [kField : Field K]
  [lField : Field L]
  [kHeights : AdmissibleAbsValues K]
  [lHeights : AdmissibleAbsValues L]
  f : K →+* L
  g : K →+* F
  A : K
  B : K
  a : K
  b : K
  x : K
  X : L
  Y : L
  cK : ℝ
  cL : ℝ
  hcK : 0 ≤ cK
  hcL : 0 ≤ cL
  compat : ∀ r : K, hOf cL (f r) = hOf cK r
  absolute : ∀ r : K, height (g r) = hOf cK r
  boundedDegree : ∀ r : K, degree (g r) ≤ D
  chart : TwistCoordinates f A B a b X Y
  coords : Y^2 = X^3+f a*X+f b
  hA : hOf cK a ≤ C*(1+J)
  hB : hOf cK b ≤ C*(1+J)
  logs : cL*(totalWeight L)*Real.log 2 ≤ C
  constants : hOf cK (-16:K)+hOf cK (4:K)+hOf cK (27:K)+cK*(totalWeight K)*Real.log 2 ≤ C
  q : ℕ → ℝ
  q₀ : q 0 = hOf cL X
  step : ∀ n, 4*q n-C*(1+J) ≤ q (n+1)
  lim : Tendsto (fun n => q n/(4:ℝ)^n) atTop (nhds (2*H))
  locals : ∀ v : K, v ≠ 0 →
    LocalData (hOf cK (scaled A B v).1) (hOf cK (scaled A B v).2)
      (hOf cK (shortDisc (scaled A B v).1 (scaled A B v).2)) δ
  newq : K → ℕ → ℝ
  newq₀ : ∀ v, v ≠ 0 → newq v 0 = hOf cK (x*v^2)
  newstep : ∀ v, v ≠ 0 → ∀ n, 4*newq v n -
      C*(1+hOf cK (scaled A B v).1+hOf cK (scaled A B v).2) ≤ newq v (n+1)
  newlim : ∀ v, v ≠ 0 → Tendsto (fun n => newq v n/(4:ℝ)^n) atTop (nhds (2*H))
  sameCanonical : ∀ v, v ≠ 0 → H = read (g (scaled A B v).1,g (scaled A B v).2,g (x*v^2))

theorem point_packet_witness {F : Type*} [Field F] {degree : F → ℕ} {D : ℕ} {height : F → ℝ}
    {read : F × F × F → ℝ} {H J C δ : ℝ} (p : PointPacket F degree D height read H J C δ)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    let M := (6+5*C)*(1+J+H)
    ∃ (A B X : F), degree A ≤ D ∧ degree B ≤ D ∧ degree X ≤ D ∧
        height A ≤ 12*M ∧ height B ≤ 12*M ∧ height X ≤ 2*H+C*(1+24*M)/3 ∧
        H = read (A,B,X) ∧ δ ≤ C+348*M := by
  letI := p.kField
  letI := p.lField
  letI := p.kHeights
  letI := p.lHeights
  obtain ⟨v,hv,h1,h2,h3,h4⟩ :=
    twist_point_model p.f p.A p.B p.a p.b p.x p.X p.Y p.cK p.cL H J C δ p.hcK p.hcL
      hH hJ hC p.compat p.chart p.coords p.hA p.hB p.logs p.constants p.q p.q₀ p.step p.lim
      p.locals p.newq p.newq₀ p.newstep p.newlim
  refine ⟨p.g (scaled p.A p.B v).1,p.g (scaled p.A p.B v).2,p.g (p.x*v^2),
    p.boundedDegree _, p.boundedDegree _, p.boundedDegree _, ?_, ?_, ?_, p.sameCanonical v hv,h4⟩
  · simpa only [p.absolute] using h1
  · simpa only [p.absolute] using h2
  · simpa only [p.absolute] using h3

theorem dynamical_lang_implies_elliptic_lang {ι F : Type*} [Field F]
    (H J normalizedDisc logNorm moduli dynamic : ι → ℝ)
    (degree : F → ℕ) (D : ℕ) (height : F → ℝ)
    (read : F × F × F → ℝ)
    (a e C C₁ b : ℝ) (ha : 0 < a) (he : 0 < e)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (pos : ∀ i, 0 < H i) (jpos : ∀ i, 0 ≤ J i)
    (proj : ∀ i, e*J i ≤ moduli i+C₁)
    (dynamicalLang : ∀ i, a*moduli i-b ≤ dynamic i)
    (conjugacy : ∀ i, dynamic i = 2*H i)
    (normalization : ∀ i, logNorm i ≤ D*normalizedDisc i)
    (northcott : ∀ T : ℝ, {z : F | degree z ≤ D ∧ height z ≤ T}.Finite)
    (points : ∀ i, PointPacket F degree D height read (H i) (J i) C (normalizedDisc i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*max 1 (max (J i) (logNorm i)) ≤ H i :=
  lang_from_point_models H J normalizedDisc logNorm moduli dynamic degree D height read
    a e C C₁ b ha he hC hC₁ hb pos jpos proj dynamicalLang conjugacy normalization northcott
    (fun i => point_packet_witness (points i) (pos i).le (jpos i) hC)

#print axioms dynamical_lang_implies_elliptic_lang


theorem orbit_from_quotient {G S : Type*} [AddCommGroup G]
    (P : G) (x : G → S) (L : S → S)
    (ht : ∀ n : ℕ, n ≠ 0 → n • P ≠ 0)
    (fiber : ∀ A B, x A = x B → A = B ∨ A = -B)
    (semi : ∀ P, L (x P) = x (2 • P)) :
    Function.Injective (fun n : ℕ => L^[n] (x P)) := by
  have he (n : ℕ) : L^[n] (x P) = x ((2^n : ℕ) • P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, semi, smul_smul, pow_succ, Nat.mul_comm]
  simpa only [he] using doubling_orbit_injective P x ht fiber

theorem dynamical_lang_full {ι F S : Type*} [Field F]
    (G : ι → Type) [∀ i, AddCommGroup (G i)]
    (P : ∀ i, G i) (x : ∀ i, G i → S) (L : ι → S → S)
    (H J normalizedDisc logNorm moduli dynamic : ι → ℝ)
    (degree : F → ℕ) (D : ℕ) (height : F → ℝ)
    (read : F × F × F → ℝ)
    (a e C C₁ b : ℝ) (ha : 0 < a) (he : 0 < e)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (pos : ∀ i, 0 < H i) (jpos : ∀ i, 0 ≤ J i)
    (proj : ∀ i, e*J i ≤ moduli i+C₁)
    (not_torsion : ∀ i (n : ℕ), n ≠ 0 → n • P i ≠ 0)
    (fibres : ∀ i A B, x i A = x i B → A = B ∨ A = -B)
    (semi : ∀ i Q, L i (x i Q) = x i (2 • Q))
    (dynamicalLang : ∀ i, Function.Injective (fun n : ℕ => (L i)^[n] (x i (P i))) →
      a*moduli i-b ≤ dynamic i)
    (conjugacy : ∀ i, dynamic i = 2*H i)
    (normalization : ∀ i, logNorm i ≤ D*normalizedDisc i)
    (northcott : ∀ T : ℝ, {z : F | degree z ≤ D ∧ height z ≤ T}.Finite)
    (points : ∀ i, PointPacket F degree D height read (H i) (J i) C (normalizedDisc i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*max 1 (max (J i) (logNorm i)) ≤ H i :=
  dynamical_lang_implies_elliptic_lang H J normalizedDisc logNorm moduli dynamic
    degree D height read a e C C₁ b ha he hC hC₁ hb pos jpos proj
    (fun i => dynamicalLang i (orbit_from_quotient (P i) (x i) (L i) (not_torsion i)
      (fibres i) (semi i))) conjugacy normalization northcott points

#print axioms orbit_from_quotient
#print axioms dynamical_lang_full
end DynamicalLang
