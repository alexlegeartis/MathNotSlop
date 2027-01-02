import Coords
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Infinite I]
variable {e : I → H} (he : Orthonormal ℝ e)
include he
lemma append_gt {k : ℕ} (u : Fin k ↪ I) (x : H) {a : ℝ} (ha : a < F e u x) :
    ∃ v : Fin (k+1) ↪ I, a < F e v x := by
  let d := F e u x-a
  have hd : 0<d := sub_pos.mpr ha
  have hsmall := (coord_cofinite he x).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < d by simpa using hd))
  have hout : ∀ᶠ i in cofinite, i ∉ range u := (finite_range u).compl_mem_cofinite
  obtain ⟨i,hi,ho⟩ := (hsmall.and hout).exists
  have hl : -d < coord e x i := by
    have H : |coord e x i| < d := by simpa using hi
    exact (abs_lt.mp H).1
  refine ⟨Fin.Embedding.snoc u ho,?_⟩
  have eq : F e (Fin.Embedding.snoc u ho) x = F e u x+weight k*coord e x i := by
    unfold F
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_last,Fin.val_castSucc,Fin.val_last]
  rw [eq]
  have h := mul_lt_mul_of_pos_left hl (weight_pos k)
  have h' := mul_le_mul_of_nonneg_right (weight_le k) hd.le
  dsimp [d] at h h'
  nlinarith
lemma pad_exact {k q : ℕ} (h : k≤q) (u : Fin k ↪ I) (x : H) {a : ℝ}
    (ha : a<F e u x) : ∃ v : Fin q ↪ I,a<F e v x := by
  induction q with
  | zero =>
    have hk : k=0 := by omega
    subst k; exact ⟨u,ha⟩
  | succ q ih =>
    by_cases h' : k≤q
    · obtain ⟨v,hv⟩ := ih h'
      exact append_gt he v x hv
    · have hEq : k=q+1 := by omega
      subst k; exact ⟨u,ha⟩
lemma F_split {q m : ℕ} (u : Fin (q+m) ↪ I) (x : H) :
    F e u x = F e ((Fin.castAddEmb m).trans u) x+
      weight q * F e ((Fin.natAddEmb q).trans u) x := by
  unfold F
  rw [Fin.sum_univ_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp [weight,pow_add,mul_assoc]
lemma truncated_gt (x : H) (q : ℕ) {s : ℝ} (hs : s+weight q*(2*‖x‖) < Wt e x) :
    ∃ v : Fin q ↪ I,s < F e v x := by
  obtain ⟨k,u,hu⟩ := near_W hs
  by_cases hk : k≤q
  · have H : 0≤weight q*(2*‖x‖) := by positivity [weight_pos q]
    exact pad_exact he hk u x (by linarith)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
    rw [F_split he u x] at hu
    have B := (le_abs_self _).trans (F_bound he ((Fin.natAddEmb q).trans u) x)
    refine ⟨(Fin.castAddEmb m).trans u,?_⟩
    linarith [mul_le_mul_of_nonneg_left B (weight_pos q).le]
omit he in
lemma weight_tendsto : Tendsto weight atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
end MP
