import Cells
import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Connected
namespace Hoehner
open MeasureTheory Metric Set
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {N : ℕ} [NeZero N] (σ : Measure (U E)) [IsFiniteMeasure σ]
lemma push_sphere (a : Fin N → E) (ha : ∀ i, ‖a i‖ ≤ 1) (u : U E) :
    ∃ b : Fin N → E, (∀ i, ‖b i‖ = 1) ∧ polyMean σ a ≤ polyMean σ b := by
  have H (v : E) : ∃ w : E, ‖w‖ = 1 ∧ ⟪w,v⟫_ℝ = ‖v‖ := by
    by_cases hv : v = 0
    · exact ⟨u,unit_norm u,by simp [hv]⟩
    have hp := norm_pos_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  choose b hb he using fun i => H (moment σ a i)
  refine ⟨b,hb,?_⟩
  rw [← fixedMean_self σ a]
  apply le_trans _ (fixedMean_le σ a b)
  apply Finset.sum_le_sum
  intro i _
  rw [he]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (ha i) (norm_nonneg (moment σ a i))))

lemma sphere_distinct (hd : 3 ≤ Module.finrank ℝ E)
    (full : ∀ s : Set (U E), IsOpen s → s.Nonempty → σ s ≠ 0)
    (a : Fin N → E) (ha : ∀ i, ‖a i‖ = 1)
    (hm : ∀ b : Fin N → E, (∀ i, ‖b i‖ = 1) → polyMean σ b ≤ polyMean σ a) :
    Function.Injective a := by
  classical
  intro i j hij
  by_contra hn
  have hc := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (show 1 < Module.finrank ℝ E by omega)) (0:E) (show (0:ℝ) ≤ 1 by norm_num)
  have ht : (sphere (0:E) 1).Nontrivial := by
    refine ⟨a i,by simp [mem_sphere,ha],-a i,by simp [mem_sphere,ha],?_⟩
    intro he
    have hh : (2:ℝ) • a i = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact he.symm
    have hz := (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simpa [hz] using ha i
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp
    (show ¬sphere (0:E) 1 ⊆ range a from fun h =>
      hc.isPreconnected.infinite_of_nontrivial ht ((finite_range a).subset h))
  let u : U E := ⟨x,hx⟩
  let b := Function.update a i x
  have hb : ∀ k, ‖b k‖ = 1 := by
    intro k
    by_cases h : k=i
    · subst k; change ‖Function.update a i x i‖ = 1; rw [Function.update_self]; exact unit_norm u
    · simp [b,h,ha]
  have hle (v : U E) : score a v ≤ score b v := by
    apply score_le
    intro k
    by_cases h : k=i
    · subst k; rw [hij]; simpa [b,Ne.symm hn] using score_ge b v j
    · simpa [b,h] using score_ge b v k
  have heq : polyMean σ a = polyMean σ b :=
    le_antisymm (integral_mono (score_int σ a) (score_int σ b) hle) (hm b hb)
  have hae := (integral_eq_iff_of_ae_le (score_int σ a) (score_int σ b)
    (ae_of_all _ hle)).mp heq
  let S := {v : U E | score a v < score b v}
  have hs : IsOpen S := isOpen_lt ((score_cont a).comp continuous_subtype_val)
    ((score_cont b).comp continuous_subtype_val)
  have hu : u ∈ S := by
    obtain ⟨k,hk⟩ := score_attains a u
    have hd' : a k ≠ (u:E) := fun e => hout ⟨k,e⟩
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd'))
    rw [norm_sub_sq_real,ha,unit_norm] at hp
    have h1 := score_ge b u i
    have hx' : b i = (u:E) := Function.update_self _ _ _
    rw [hx',real_inner_self_eq_norm_sq,unit_norm] at h1
    change score a u < score b u
    linarith
  apply full S hs ⟨u,hu⟩
  apply measure_mono_null _ (ae_iff.mp hae)
  intro v hv
  exact ne_of_lt hv
end Hoehner
