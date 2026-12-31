import Atomic
open Real Filter Set Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
abbrev Bits (m : ℕ) := Fin m → Bool
-- using inverse of a natural power, not a real exponent
def cubeW (m : ℕ) : ℝ := ((2:ℝ)^m)⁻¹
def refresh (a t : ℝ) (i : ℕ) : ℝ := Real.exp (-t*rate a i)
def factor (v : ℝ) (b c : Bool) : ℝ := if b=c then 1+v else 1-v
def kernel {m : ℕ} (a t : ℝ) (b c : Bits m) : ℝ :=
  ∏ i : Fin m, factor (refresh a t i) (b i) (c i)
def cubeNorm1 {m : ℕ} (g : Bits m → ℝ) : ℝ := ∑ b, |g b|
def cubeNormSq {m : ℕ} (f : Bits m → ℝ) : ℝ := cubeW m*∑ b, (f b)^2
def cubeAction {m : ℕ} (a t : ℝ) (g : Bits m → ℝ) (b : Bits m) : ℝ :=
  ∑ c, kernel a t b c*g c
def cubeMoment (a t : ℝ) (m : ℕ) : ℝ := ∏ i : Fin m, (1+(refresh a t i)^2)
theorem cubeW_pos (m : ℕ) : 0<cubeW m := by unfold cubeW; positivity
theorem factor_sqsum (v : ℝ) (c : Bool) :
    (∑ b : Bool, (factor v b c)^2/2)=1+v^2 := by
  cases c <;> simp [factor, Fintype.sum_bool] <;> ring

theorem cube_column {m : ℕ} (a t : ℝ) (c : Bits m) :
    cubeNormSq (fun b => kernel a t b c)=cubeMoment a t m := by
  classical
  unfold cubeNormSq cubeMoment kernel
  have h : (∑ b : Bits m, ∏ i : Fin m, (factor (refresh a t i) (b i) (c i))^2/2)
      = ∏ i : Fin m, ∑ z : Bool, (factor (refresh a t i) z (c i))^2/2 := by
    simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i : Fin m => fun z : Bool => (factor (refresh a t i) z (c i))^2/2))
  simp_rw [factor_sqsum] at h
  rw [←h]
  simp_rw [Finset.prod_div_distrib,Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ←Finset.prod_pow,div_eq_mul_inv]
  unfold cubeW
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem cube_kernel_bound {m : ℕ} (a t : ℝ) (g : Bits m→ℝ) (b : Bits m) :
    (cubeAction a t g b)^2≤cubeNorm1 g*∑ c, |g c| *(kernel a t b c)^2 := by
  unfold cubeAction cubeNorm1
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => abs_nonneg _) (fun i _ => by positivity)
  intro i hi
  rw [mul_pow,←sq_abs (g i)]
  ring_nf
  exact le_rfl

theorem cube_action_bound {m : ℕ} (a t : ℝ) (g : Bits m→ℝ) (h1 : cubeNorm1 g≤1) :
    cubeNormSq (cubeAction a t g)≤cubeMoment a t m := by
  have h0 : 0≤cubeNorm1 g := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hn : ∀ b : Bits m, (cubeAction a t g b)^2≤∑ c, |g c| *(kernel a t b c)^2 := by
    intro b
    refine (cube_kernel_bound a t g b).trans ?_
    have hp : 0≤∑ c, |g c| *(kernel a t b c)^2 := Finset.sum_nonneg (fun _ _ => by positivity)
    simpa using mul_le_mul_of_nonneg_right h1 hp
  have hs := Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset (Bits m))) => hn b)
  unfold cubeNormSq
  refine (mul_le_mul_of_nonneg_left hs (cubeW_pos m).le).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  have hsum : (∑ c : Bits m, cubeW m*∑ b : Bits m, |g c| *(kernel a t b c)^2)
      =∑ c : Bits m, |g c| *cubeMoment a t m := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [←Finset.mul_sum]
    have he := cube_column a t c
    unfold cubeNormSq at he
    linear_combination |g c| *he
  rw [hsum,←Finset.sum_mul]
  have hp : 0≤cubeMoment a t m := Finset.prod_nonneg (fun _ _ => by positivity)
  have hh := mul_le_mul_of_nonneg_right h1 hp
  simpa [cubeNorm1] using hh

def cubeAtom {m : ℕ} (c : Bits m) (b : Bits m) : ℝ := if b=c then 1 else 0
theorem cubeAtom_norm1 {m : ℕ} (c : Bits m) : cubeNorm1 (cubeAtom c)=1 := by
  classical
  unfold cubeNorm1
  rw [Finset.sum_eq_single c]
  · simp [cubeAtom]
  · intro b hb hne; simp [cubeAtom,hne]
  · simp
theorem cubeAtom_action {m : ℕ} (a t : ℝ) (c : Bits m) :
    cubeAction a t (cubeAtom c)=fun b => kernel a t b c := by
  classical
  funext b
  unfold cubeAction
  rw [Finset.sum_eq_single c]
  · simp [cubeAtom]
  · intro c' hc' hne; simp [cubeAtom,hne]
  · simp

theorem cube_heat_exact (a t : ℝ) (m : ℕ) :
    sSup {z | ∃ g : Bits m→ℝ, cubeNorm1 g≤1 ∧ cubeNormSq (cubeAction a t g)=z}
      =cubeMoment a t m := by
  let S := {z | ∃ g : Bits m→ℝ, cubeNorm1 g≤1 ∧ cubeNormSq (cubeAction a t g)=z}
  have hb : ∀ z∈S, z≤cubeMoment a t m := by
    rintro z ⟨g,hg,rfl⟩; exact cube_action_bound a t g hg
  have hm : cubeMoment a t m∈S := by
    let c : Bits m := fun _ => false
    refine ⟨cubeAtom c, (cubeAtom_norm1 c).le,?_⟩
    rw [cubeAtom_action,cube_column]
  exact le_antisymm (csSup_le ⟨_,hm⟩ hb) (le_csSup ⟨_,hb⟩ hm)
end BM

