import Volume

open scoped BigOperators
open MeasureTheory
namespace SchneiderThree

/-- The volume expansion at unit dilations plus Schneider's deletion and
    the classical coefficients in orders one and two. -/
structure SchneiderInputs (m : ℕ) (K : Set R3) (a b : ℝ) : Type where
  coeff : (Fin (m+1) → ℕ) → ℝ
  unit : volR (diffBody m K) = ∑ d ∈ totalDeficits (Fin (m+1)), coeff d
  one : ∀ i, coeff (oneThree i) = volR K ^ m
  two : ∀ i k, i ≠ k → coeff (twoOne i k) = 3 * a * volR K ^ (m-1)
  three : ∀ s : Finset (Fin (m+1)), s.card = 3 →
    coeff (allOne s) = b * volR K ^ (m-2)

theorem ratio_from_volume {m : ℕ} (hm : 2 ≤ m) {K : Set R3} {a b : ℝ}
    (hv : 0 < volR K) (h : SchneiderInputs m K a b) :
    ratio m K = value m (a / volR K) (b / volR K ^ 2) :=
  volume_assembly m hm K a b hv h.coeff h.unit h.one h.two h.three

theorem schneider_sharp_from_cone {m : ℕ} (hm : 2 ≤ m) (K C : Set R3)
    (ellipsoid symmetric : Prop) {a b P : ℝ}
    (vK : 0 < volR K) (vKC : volR K ≤ volR C)
    (blaschkeStrict : ¬ symmetric → volR K < volR C)
    (hk : SchneiderInputs m K a b)
    (hc : SchneiderInputs m C (volR C) ((3/4:ℝ)*P))
    (minkowski : volR K ≤ a)
    (cone : (3/4:ℝ)*P ≤ b)
    (projection_pos : 0 < P)
    (petty : (3/4:ℝ)*Real.pi^2 ≤ P / volR K^2)
    (pettyEq : P / volR K^2 = (3/4:ℝ)*Real.pi^2 → ellipsoid)
    (ellipsoidData : ellipsoid → a = volR K ∧ b / volR K^2 = (9/16:ℝ)*Real.pi^2) :
    value m 1 ((9/16:ℝ)*Real.pi^2) ≤ ratio m K ∧
    (ratio m K = value m 1 ((9/16:ℝ)*Real.pi^2) ↔ ellipsoid) ∧
    ratio m C ≤ ratio m K ∧ (¬ symmetric → ratio m C < ratio m K) := by
  have vC := vK.trans_le vKC
  have ha : 1 ≤ a / volR K := (le_div_iff₀ vK).mpr (by simpa using minkowski)
  have he : ellipsoid → a / volR K = 1 ∧ b / volR K^2 = (9/16:ℝ)*Real.pi^2 := by
    intro h
    obtain ⟨h1,h2⟩ := ellipsoidData h
    exact ⟨by rw [h1,div_self vK.ne'],h2⟩
  have hb : (3/4:ℝ)*(P/volR K^2) ≤ b/volR K^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right cone (by positivity)
  have S := sharp_scalar hm ha hb petty ellipsoid pettyEq he
  have T := blaschke_scalar hm ha vK vKC projection_pos cone
  rw [ratio_from_volume hm vK hk, ratio_from_volume hm vC hc, div_self vC.ne']
  exact ⟨S.1,S.2,T.1,fun h => T.2 (blaschkeStrict h)⟩

#print axioms schneider_sharp_from_cone

def IsEllipsoid (K : Set R3) : Prop :=
  ∃ (a : R3) (L : R3 ≃ₗ[ℝ] R3),
    K = (fun x => a + L x) '' {x | ∑ i, (x i)^2 ≤ (1 : ℝ)}

def HasCenter (K : Set R3) : Prop :=
  ∃ a : R3, ∀ x, x ∈ K ↔ (a + a - x) ∈ K

theorem ellipsoid_has_center {K : Set R3} : IsEllipsoid K → HasCenter K := by
  rintro ⟨a,L,rfl⟩
  have reflect (x : R3) (hx : x ∈ (fun y => a + L y) '' {y | ∑ i, (y i)^2 ≤ (1 : ℝ)}) :
      a + a - x ∈ (fun y => a + L y) '' {y | ∑ i, (y i)^2 ≤ (1 : ℝ)} := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨-y, ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, Pi.neg_apply, neg_sq] using hy
    · dsimp only
      rw [map_neg]
      abel
  refine ⟨a, fun x => ⟨reflect x, ?_⟩⟩
  intro hx
  have hh := reflect _ hx
  convert hh using 1
  abel

theorem schneider_three {m : ℕ} (hm : 2 ≤ m) (K C : Set R3) {a P : ℝ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u r e : V)
    (swap12 : ∀ x y z, B x y z = B y x z)
    (swap23 : ∀ x y z, B x y z = B x z y)
    (even : e = (1/2:ℝ) • (u+r))
    (refl0 : B r r r = B u u u)
    (refl1 : B r r u = B u u r)
    (symmetric_cone : B e e e = (3/4:ℝ)*P)
    (mixed_AF : (B u e e)^2 ≥ B u r e * B e e e)
    (vK : 0 < volR K) (vKC : volR K ≤ volR C)
    (blaschkeStrict : ¬ HasCenter K → volR K < volR C)
    (hk : SchneiderInputs m K a (B u u u))
    (hc : SchneiderInputs m C (volR C) (B e e e))
    (minkowski : volR K ≤ a)
    (projection_pos : 0 < P)
    (petty : (3/4:ℝ)*Real.pi^2 ≤ P / volR K^2)
    (pettyEq : P / volR K^2 = (3/4:ℝ)*Real.pi^2 ↔ IsEllipsoid K)
    (symmetricMixed : HasCenter K → a = volR K)
    (symmetricWeil : HasCenter K → B u u u = (3/4:ℝ)*P) :
    value m 1 ((9/16:ℝ)*Real.pi^2) ≤ ratio m K ∧
    (ratio m K = value m 1 ((9/16:ℝ)*Real.pi^2) ↔ IsEllipsoid K) ∧
    ratio m C ≤ ratio m K ∧ (¬ HasCenter K → ratio m C < ratio m K) := by
  have hp : 0 < B e e e := by rw [symmetric_cone]; positivity
  have hB := cone_bound_from_mixed_AF B swap12 swap23 u r e even refl0 refl1 hp mixed_AF
  rw [symmetric_cone] at hB hc
  have hh : IsEllipsoid K → a = volR K ∧ B u u u / volR K^2 = (9/16:ℝ)*Real.pi^2 := by
    intro he
    have hs := ellipsoid_has_center he
    refine ⟨symmetricMixed hs, ?_⟩
    rw [symmetricWeil hs, mul_div_assoc, pettyEq.mpr he]
    ring
  exact schneider_sharp_from_cone hm K C (IsEllipsoid K) (HasCenter K)
    vK vKC blaschkeStrict hk hc minkowski hB projection_pos petty pettyEq.mp hh

#print axioms schneider_three
end SchneiderThree
