import Poly
open Filter Set
open scoped Topology
namespace GuoQi
lemma S_split0 {p : ℕ} (hp : 1 < p) {u : ℝ} (hu : 0 < u) :
    S p u = (u^p)⁻¹ + R p u := by
  unfold R S
  rw [(term_sum hp hu).tsum_eq_zero_add]
  simp only [term,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one]
  congr 1
  apply tsum_congr
  intro i
  rw [show (i:ℝ)+1+u = i+(u+1) by ring]

lemma S_scaled0 {p : ℕ} (hp : 1 < p) :
    Tendsto (fun u : ℝ => u^p*S p u) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : Tendsto (R p) (𝓝[>] 0) (𝓝 (S p (0+1))) :=
    ((S_cont hp).continuousAt (Ioi_mem_nhds (by norm_num : (0:ℝ)<0+1))).tendsto.comp
      (ht.add_const 1)
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.add ((ht.pow p).mul hr)
  simp only [zero_pow (by omega : p ≠ 0), zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h0 : 0 < u := hu
  simp [S_split0 hp h0, mul_add, mul_inv_cancel₀ (pow_ne_zero p h0.ne')]

lemma G_zero {j : ℕ} (hj : 2 ≤ j) : Tendsto (G j) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht2 : Tendsto (fun u : ℝ => u^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.pow 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos (show 0 < u from hu) 2
  have h1 := (S_scaled0 hj).comp ht2
  have h2 := (((ht.pow 2).sub_const 1).const_mul (j:ℝ)).mul
    ((ht.pow (j-1)).mul (S_scaled0 (show 1 < j+1 by omega)))
  have h := h1.add h2
  simp only [zero_pow (show j-1 ≠ 0 by omega),zero_mul,mul_zero,add_zero] at h
  have hz : Tendsto (fun u : ℝ => u^(2*j)*G j u) (𝓝[>] 0) (𝓝 1) := by
    apply h.congr'
    filter_upwards with u
    simp only [Function.comp_apply,G,← pow_mul]
    rw [← mul_assoc (u^(j-1)),show u^(j-1)*u^(j+1) = u^(2*j) by rw [← pow_add]; congr 1; omega] <;> ring
  have hi : Tendsto (fun u : ℝ => u⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hh := hz.pos_mul_atTop (by norm_num) ((tendsto_pow_atTop (show 2*j ≠ 0 by omega)).comp hi)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  simp only [Function.comp_apply,id_eq,inv_pow]
  field_simp

lemma G_atTop (asy : ∀ p : ℕ, 1 < p → Tendsto (fun u:ℝ => u^(p-1)*S p u) atTop
    (𝓝 ((p-1:ℕ):ℝ)⁻¹)) {j : ℕ} (hj : 2 ≤ j) :
    Tendsto (G j) atTop (𝓝 (if j=2 then 1 else 0)) := by
  have hz (p : ℕ) (hp : 1 < p) : Tendsto (S p) atTop (𝓝 0) := by
    have h := (asy p hp).div_atTop (tendsto_pow_atTop (by omega : p-1 ≠ 0))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    field_simp
  have h2 : Tendsto (fun u:ℝ => u^2*S (j+1) u) atTop
      (𝓝 (if j=2 then (j:ℝ)⁻¹ else 0)) := by
    have h := asy (j+1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    split_ifs with he
    · subst j; exact h
    · apply (h.div_atTop (tendsto_pow_atTop (by omega : j-2 ≠ 0))).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      rw [show u^j = u^2*u^(j-2) by rw [← pow_add,Nat.add_sub_of_le hj]]
      field_simp
  have h := ((hz j hj).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).add
    ((h2.sub (hz (j+1) (by omega))).const_mul (j:ℝ))
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [sub_zero,zero_add,mul_ite,mul_inv_cancel₀ hj0,mul_zero] at h
  apply h.congr'
  filter_upwards with u
  simp only [Function.comp_apply,G]
  ring
end GuoQi
