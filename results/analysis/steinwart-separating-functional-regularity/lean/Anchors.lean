import Threshold

namespace Steinwart
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The oriented family on a level interval. Existence and norm-one uniqueness
    for the original assumptions are Steinwart's Theorem 2.4. -/
structure Family (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : Set E
  G : E → ℝ
  J : Set ℝ
  Z : ℝ → E →L[ℝ] ℝ
  convexB : Convex ℝ B
  pos : ∀ r ∈ J, ∀ x ∈ B, 0 < Z r x ↔ r < G x
  neg : ∀ r ∈ J, ∀ x ∈ B, Z r x < 0 ↔ G x < r
  normOne : ∀ r ∈ J, ‖Z r‖ = 1

namespace Family
variable (D : Family E) (m p : E)

def K (r : ℝ) : E →L[ℝ] ℝ := (-D.Z r m)⁻¹ • D.Z r
def L (r : ℝ) : E →L[ℝ] ℝ := (D.Z r p)⁻¹ • D.Z r
def gamma (r : ℝ) : ℝ := D.K m r p

variable (hm : m ∈ D.B) (hp : p ∈ D.B)
variable (hlo : ∀ r ∈ D.J, D.G m < r) (hhi : ∀ r ∈ D.J, r < D.G p)

include hm hlo in
theorem left_denom (r : ℝ) (hr : r ∈ D.J) : 0 < -D.Z r m := by
  exact neg_pos.mpr ((D.neg r hr m hm).2 (hlo r hr))

include hp hhi in
theorem right_denom (r : ℝ) (hr : r ∈ D.J) : 0 < D.Z r p :=
  (D.pos r hr p hp).2 (hhi r hr)

include hm hlo in
theorem K_anchor (r : ℝ) (hr : r ∈ D.J) : D.K m r m = -1 := by
  have hn := D.left_denom m hm hlo r hr
  simp only [K, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hz : D.Z r m ≠ 0 := by linarith
  simp [hz, inv_neg, mul_comm]

include hp hhi in
theorem L_anchor (r : ℝ) (hr : r ∈ D.J) : D.L p r p = 1 := by
  have hn := D.right_denom p hp hhi r hr
  simp only [L, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

include hm hlo in
theorem K_pos (r : ℝ) (hr : r ∈ D.J) (x : E) (hx : x ∈ D.B) :
    0 < D.K m r x ↔ r < D.G x := by
  have h := inv_pos.mpr (D.left_denom m hm hlo r hr)
  simpa only [K, ContinuousLinearMap.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left h] using D.pos r hr x hx

include hm hlo in
theorem K_neg (r : ℝ) (hr : r ∈ D.J) (x : E) (hx : x ∈ D.B) :
    D.K m r x < 0 ↔ D.G x < r := by
  have h := inv_pos.mpr (D.left_denom m hm hlo r hr)
  rw [← D.neg r hr x hx]
  simp only [K, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun hneg => by by_contra! hh; exact (not_lt_of_ge (mul_nonneg h.le hh)) hneg, fun hn => mul_neg_of_pos_of_neg h hn⟩

include hp hhi in
theorem L_pos (r : ℝ) (hr : r ∈ D.J) (x : E) (hx : x ∈ D.B) :
    0 < D.L p r x ↔ r < D.G x := by
  have h := inv_pos.mpr (D.right_denom p hp hhi r hr)
  simpa only [L, ContinuousLinearMap.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left h] using D.pos r hr x hx

include hp hhi in
theorem L_neg (r : ℝ) (hr : r ∈ D.J) (x : E) (hx : x ∈ D.B) :
    D.L p r x < 0 ↔ D.G x < r := by
  have h := inv_pos.mpr (D.right_denom p hp hhi r hr)
  rw [← D.neg r hr x hx]
  simp only [L, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun hneg => by by_contra! hh; exact (not_lt_of_ge (mul_nonneg h.le hh)) hneg, fun hn => mul_neg_of_pos_of_neg h hn⟩

include hm hp hlo hhi in
theorem gamma_pos (r : ℝ) (hr : r ∈ D.J) : 0 < D.gamma m p r :=
  (D.K_pos m hm hlo r hr p hp).2 (hhi r hr)

include hm hp hlo hhi in
theorem K_eq (r : ℝ) (hr : r ∈ D.J) (x : E) :
    D.K m r x = D.gamma m p r * D.L p r x := by
  have hn := D.left_denom m hm hlo r hr
  have hn' := D.right_denom p hp hhi r hr
  simp only [gamma, K, L, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

include hm hp hlo hhi in
theorem split (r : ℝ) (hr : r ∈ D.J) (x : E) :
    D.K m r x = max (D.K m r x) 0 - D.gamma m p r * max (-D.L p r x) 0 := by
  have hg := D.gamma_pos m p hm hp hlo hhi r hr
  have hk := D.K_eq m p hm hp hlo hhi r hr x
  by_cases h : 0 ≤ D.L p r x
  · have hK : 0 ≤ D.K m r x := by rw [hk]; exact mul_nonneg hg.le h
    rw [max_eq_left hK, max_eq_right (neg_nonpos.mpr h)]
    ring
  · have hh : D.L p r x ≤ 0 := le_of_not_ge h
    have hK : D.K m r x ≤ 0 := by rw [hk]; exact mul_nonpos_of_nonneg_of_nonpos hg.le hh
    rw [max_eq_right hK,
      max_eq_left (neg_nonneg.mpr hh), hk]
    ring

include hm hlo in
theorem K_part (x : E) (hx : x ∈ D.B) :
    ContinuousOn (fun r => max (D.K m r x) 0) D.J ∧
    AntitoneOn (fun r => max (D.K m r x) 0) D.J :=
  positive_cutoff D.B D.G D.J (D.K m) m x D.convexB hm hx
    (D.K_anchor m hm hlo) (D.K_pos m hm hlo) (D.K_neg m hm hlo)

include hp hhi in
theorem L_part (x : E) (hx : x ∈ D.B) :
    ContinuousOn (fun r => max (-D.L p r x) 0) D.J ∧
    MonotoneOn (fun r => max (-D.L p r x) 0) D.J := by
  let J' : Set ℝ := {r | -r ∈ D.J}
  have H := positive_cutoff D.B (fun y => -D.G y) J'
    (fun r => -D.L p (-r)) p x D.convexB hp hx
    (by intro r hr; simpa using congrArg Neg.neg (D.L_anchor p hp hhi (-r) hr))
    (by intro r hr y hy; change -r ∈ D.J at hr
        simp only [ContinuousLinearMap.neg_apply]
        have h := D.L_neg p hp hhi (-r) hr y hy
        constructor <;> intro he
        · have hh : D.L p (-r) y < 0 := by linarith
          linarith [h.mp hh]
        · have hh : D.G y < -r := by linarith
          linarith [h.mpr hh])
    (by intro r hr y hy; change -r ∈ D.J at hr
        simp only [ContinuousLinearMap.neg_apply]
        have h := D.L_pos p hp hhi (-r) hr y hy
        constructor <;> intro he
        · have hh : 0 < D.L p (-r) y := by linarith
          linarith [h.mp hh]
        · have hh : -r < D.G y := by linarith
          linarith [h.mpr hh])
  dsimp only at H
  constructor
  · have hcont : ContinuousOn (fun r : ℝ => -r) D.J := continuous_neg.continuousOn
    have hmap : Set.MapsTo (fun r : ℝ => -r) D.J J' := by
      intro r hr
      change -(-r) ∈ D.J
      simpa
    simpa [Function.comp_def] using H.1.comp hcont hmap
  · intro r hr s hs hrs
    have hr' : -r ∈ J' := by change -(-r) ∈ D.J; simpa
    have hs' : -s ∈ J' := by change -(-s) ∈ D.J; simpa
    simpa using H.2 hs' hr' (neg_le_neg hrs)

include hm hp hlo hhi in
include hm hp hlo hhi in
theorem gamma_regular :
    ContinuousOn (D.gamma m p) D.J ∧ AntitoneOn (D.gamma m p) D.J := by
  have h := D.K_part m hm hlo p hp
  have heq : ∀ r ∈ D.J, max (D.K m r p) 0 = D.gamma m p r :=
    fun r hr => max_eq_left (D.gamma_pos m p hm hp hlo hhi r hr).le
  exact ⟨h.1.congr (fun r hr => (heq r hr).symm),
    fun r hr s hs hrs => by rw [← heq r hr, ← heq s hs]; exact h.2 hr hs hrs⟩

include hm hp hlo hhi in
theorem K_B_cont (x : E) (hx : x ∈ D.B) : ContinuousOn (fun r => D.K m r x) D.J := by
  have h₁ := (D.K_part m hm hlo x hx).1
  have h₂ := (D.L_part p hp hhi x hx).1
  have hg := (D.gamma_regular m p hm hp hlo hhi).1
  exact (h₁.sub (hg.mul h₂)).congr (fun r hr => D.split m p hm hp hlo hhi r hr x)

end Family
end
end Steinwart
