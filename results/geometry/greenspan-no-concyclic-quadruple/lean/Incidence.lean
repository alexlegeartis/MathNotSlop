import Moments
import StrictThree
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace Greenspan
noncomputable section
lemma no_four {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z) :
    ¬ Concyclic (fun i => G b (z i)) := by
  intro hc
  obtain ⟨w,hw,hn,hs⟩ := of_concyclic _ hc
  have h0 := sphere_m0 hb hb1 hz hw hs
  have h1 := moment_one hb hb1 hz hw
  have h2 := moment_two hb hb1 hz hw
  rw [h0,mul_eq_zero] at h2
  have h2' : M (wt b z w) z 2=0 := h2.resolve_left (by exact_mod_cast hb.ne')
  have hm := negM_eq_conj (c:=wt b z w) hz
  rw [h1,map_zero] at hm
  apply wt_ne hb hb1 hz hn
  apply moments_zero_imp hi hz hm
  intro k hk
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases h with rfl|rfl|rfl <;> assumption
def e1 (z : Fin 3 → ℂ) : ℂ := z 0+z 1+z 2
def e2 (z : Fin 3 → ℂ) : ℂ := z 0*z 1+z 1*z 2+z 2*z 0
def e3 (z : Fin 3 → ℂ) : ℂ := z 0*z 1*z 2
lemma cubic {z : Fin 3 → ℂ} (hz : ∀ i, z i ≠ 0) (i : Fin 3) :
    z i^2 - e1 z*z i+e2 z-e3 z/z i = 0 := by
  unfold e1 e2 e3
  have hh := hz i
  fin_cases i
  · change z 0^2-(z 0+z 1+z 2)*z 0+(z 0*z 1+z 1*z 2+z 2*z 0)-(z 0*z 1*z 2)/z 0=0
    field_simp [hz 0] <;> ring
  · change z 1^2-(z 0+z 1+z 2)*z 1+(z 0*z 1+z 1*z 2+z 2*z 0)-(z 0*z 1*z 2)/z 1=0
    field_simp [hz 1] <;> ring
  · change z 2^2-(z 0+z 1+z 2)*z 2+(z 0*z 1+z 1*z 2+z 2*z 0)-(z 0*z 1*z 2)/z 2=0
    field_simp [hz 2] <;> ring
lemma cubic_moments (z : Fin 3 → ℂ) (hz : ∀ i, z i ≠ 0) (c : Fin 3 → ℝ) :
    M c z 2 - e1 z*M c z 1 + e2 z*M c z 0 - e3 z*negM c z = 0 := by
  have he : M c z 2 - e1 z*M c z 1 + e2 z*M c z 0 - e3 z*negM c z =
    ∑ i, (c i : ℂ)*(z i^2-e1 z*z i+e2 z-e3 z/z i) := by
    unfold M negM
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,pow_one,pow_zero,mul_one]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  simp [cubic hz]
lemma e2_lt {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z) :
    ‖e2 z‖ < 3 := by
  unfold e2
  apply strict_three
  · rw [norm_mul,hz,hz,one_mul]
  · rw [norm_mul,hz,hz,one_mul]
  · rw [norm_mul,hz,hz,one_mul]
  · intro hn
    have hh : z 0*z 1=z 2*z 1 := hn.trans (mul_comm _ _)
    have hne := unit_ne (hz 1)
    have h02 := hi (mul_right_cancel₀ hne hh)
    exact (by decide : (0:Fin 3) ≠ 2) h02
lemma no_three {b : ℝ} (hb : 0 < b) (hb3 : b ≤ 1/3)
    (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) (hi : Function.Injective z) :
    ¬ Collinear ℝ (Set.range (fun i => G b (z i))) := by
  intro h
  have hb1 : b < 1 := by linarith
  obtain ⟨w,hw,hn⟩ := (collinear_iff_dep _).1 h
  let c := wt b z w
  have h1 : M c z 1=0 := moment_one hb hb1 hz hw
  have h2 : (b:ℂ)*M c z 2 = M c z 0 := moment_two hb hb1 hz hw
  have hm := negM_eq_conj (c:=c) hz
  rw [h1,map_zero] at hm
  have h0 : M c z 0 ≠ 0 := by
    intro h0
    apply wt_ne hb hb1 hz hn
    exact moments_zero_imp hi hz hm (by
      intro k hk
      have hh : k=0 ∨ k=1 := by omega
      rcases hh with rfl|rfl <;> assumption)
  have hc := cubic_moments z (fun i => unit_ne (hz i)) c
  rw [h1,hm,mul_zero,mul_zero,sub_zero,sub_zero] at hc
  have he : ((b:ℂ)*e2 z+1)*M c z 0=0 := by
    calc
      _ = (b:ℂ)*(e2 z*M c z 0)+M c z 0 := by ring
      _ = (b:ℂ)*(M c z 2+e2 z*M c z 0) := by rw [← h2]; ring
      _ = 0 := by rw [hc,mul_zero]
  have hz' := (mul_eq_zero.mp he).resolve_right h0
  have he' : (b:ℂ)*e2 z = -1 := by linear_combination hz'
  have hn' := congrArg norm he'
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,norm_neg,norm_one] at hn'
  have hlt := e2_lt hz hi
  nlinarith [mul_lt_mul_of_pos_left hlt hb]
end
end Greenspan
