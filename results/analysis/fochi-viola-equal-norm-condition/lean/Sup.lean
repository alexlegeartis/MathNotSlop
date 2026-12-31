import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
open Set Function
namespace FochiViola
noncomputable section

/-- Finite product of real lines with its actual Mathlib sup norm. -/
abbrev SupVec (n : ℕ) := Fin n→ℝ

theorem sup_norm_of_attained {n : ℕ} (w : SupVec n) (i : Fin n) (r : ℝ)
    (hr : 0≤r) (hi : |w i|=r) (hw : ∀j,|w j|≤r) : ‖w‖=r := by
  apply le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr (by simpa [Real.norm_eq_abs] using hw))
  simpa [Real.norm_eq_abs,hi] using norm_le_pi_norm w i

/-- First two coordinate vectors, with the original ℓ∞ norm.
Adapted from the V-1320 helper's explicit calculation. -/
theorem sup4_nonparallelogram :
    ∃u v : SupVec 4,‖u+v‖^2+‖u-v‖^2≠2*(‖u‖^2+‖v‖^2) := by
  let u : SupVec 4 := fun i=>if i=0 then 1 else 0
  let v : SupVec 4 := fun i=>if i=1 then 1 else 0
  have aux (w : SupVec 4) (i : Fin 4) (hi : w i=1) (hw : ∀j,‖w j‖≤1) : ‖w‖=1 := by
    apply sup_norm_of_attained w i 1 (by norm_num)
    · simp [hi]
    · simpa [Real.norm_eq_abs] using hw
  have hu := aux u 0 rfl (by intro j; fin_cases j <;> norm_num [u,Real.norm_eq_abs])
  have hv := aux v 1 rfl (by intro j; fin_cases j <;> norm_num [v,Real.norm_eq_abs])
  have hp := aux (u+v) 0 (by norm_num [u,v]) (by intro j; fin_cases j <;> norm_num [u,v,Real.norm_eq_abs])
  have hm := aux (u-v) 0 (by norm_num [u,v]) (by intro j; fin_cases j <;> norm_num [u,v,Real.norm_eq_abs])
  exact ⟨u,v,by norm_num [hu,hv,hp,hm]⟩

/-- Exact source Example 2, printed p. 3. -/
def sourceX3 : SupVec 3 := fun _=> -1/2
def sourceY3 : SupVec 3 := ![1,-1,0]

theorem sourceX3_norm : ‖sourceX3‖=1/2 := by
  apply sup_norm_of_attained sourceX3 (0:Fin 3) (1/2) (by norm_num)
  · norm_num [sourceX3]
  · intro j; norm_num [sourceX3]

theorem sourceY3_norm : ‖sourceY3‖=1 := by
  apply sup_norm_of_attained sourceY3 (0:Fin 3) 1 (by norm_num)
  · norm_num [sourceY3]
  · intro j; fin_cases j <;> norm_num [sourceY3]

theorem sourceX3_lt : ‖sourceX3‖<‖sourceY3‖ := by rw [sourceX3_norm,sourceY3_norm]; norm_num

def partner3 (z : SupVec 3) : SupVec 3 := (2:ℝ)•sourceX3-z

theorem partner3_coord (z : SupVec 3) (i : Fin 3) : partner3 z i= -1-z i := by
  simp [partner3,sourceX3,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem partner3_involution (z : SupVec 3) : partner3 (partner3 z)=z := by
  funext i; rw [partner3_coord,partner3_coord]; ring

/-- Equal radius 1 of both source witnesses forces every coordinate
into the interval [-1,0]. -/
theorem source_cube_coords {z : SupVec 3} (hz : ‖z‖=1) (hw : ‖partner3 z‖=1) :
    ∀i,-1≤z i ∧ z i≤0 := by
  intro i
  have hz' : |z i|≤1 := by simpa [Real.norm_eq_abs,hz] using norm_le_pi_norm z i
  have hw' : |-1-z i|≤1 := by
    simpa [Real.norm_eq_abs,partner3_coord,hw] using norm_le_pi_norm (partner3 z) i
  have P := abs_le.mp hz'
  have Q := abs_le.mp hw'
  exact ⟨P.1,by linarith [Q.1]⟩

/-- In the source box, the second coordinate dominates the plus norm. -/
theorem source_plus_formula (z : SupVec 3) (hz : ∀i,-1≤z i ∧ z i≤0) :
    ‖sourceY3+z‖=1-z 1 := by
  have hr : 0≤1-z 1 := by linarith [(hz 1).2]
  apply sup_norm_of_attained (sourceY3+z) (1:Fin 3) (1-z 1) hr
  · change |-1+z 1|=1-z 1
    rw [abs_of_nonpos (by linarith [(hz 1).2])]
    ring
  · intro j
    fin_cases j
    · change |1+z 0|≤1-z 1
      rw [abs_of_nonneg (by linarith [(hz 0).1])]
      linarith [(hz 0).2,(hz 1).2]
    · change |-1+z 1|≤1-z 1
      rw [abs_of_nonpos (by linarith [(hz 1).2])]
      ring_nf; rfl
    · change |0+z 2|≤1-z 1
      rw [zero_add,abs_of_nonpos (hz 2).2]
      linarith [(hz 2).1,(hz 1).2]

/-- Similarly, the first coordinate dominates the minus norm. -/
theorem source_minus_formula (z : SupVec 3) (hz : ∀i,-1≤z i ∧ z i≤0) :
    ‖sourceY3-z‖=1-z 0 := by
  have hr : 0≤1-z 0 := by linarith [(hz 0).2]
  apply sup_norm_of_attained (sourceY3-z) (0:Fin 3) (1-z 0) hr
  · change |1-z 0|=1-z 0
    exact abs_of_nonneg hr
  · intro j
    fin_cases j
    · change |1-z 0|≤1-z 0
      rw [abs_of_nonneg hr]
    · change |-1-z 1|≤1-z 0
      rw [abs_of_nonpos (by linarith [(hz 1).1])]
      linarith [(hz 1).2,(hz 0).2]
    · change |0-z 2|≤1-z 0
      rw [zero_sub,abs_neg,abs_of_nonpos (hz 2).2]
      linarith [(hz 2).1,(hz 0).2]

/-- If the first two coordinates equal -1/2 in the source box and
the norm equals 1, the last coordinate must be -1. -/
theorem source_last_coord {z : SupVec 3} (hz : ‖z‖=1)
    (hbox : ∀i,-1≤z i ∧ z i≤0) (h0 : z 0= -1/2) (h1 : z 1= -1/2) : z 2= -1 := by
  by_contra hn
  have hp : -1<z 2 := lt_of_le_of_ne (hbox 2).1 (Ne.symm hn)
  have ht : ‖z‖<1 := (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).mpr (by
    intro i
    fin_cases i
    · change |z 0|<1
      rw [h0]; norm_num
    · change |z 1|<1
      rw [h1]; norm_num
    · change |z 2|<1
      rw [abs_of_nonpos (hbox 2).2]
      linarith)
  linarith

/-- No witness in the *literal* original Example 2. A short
coordinate-dominance calculation handles all cases simultaneously. -/
theorem source_example_two_no_witness :
    ¬∃z : SupVec 3,‖z‖=‖sourceY3‖ ∧ ‖partner3 z‖=‖sourceY3‖ ∧
      ‖sourceY3+z‖=‖sourceY3+partner3 z‖ ∧
      ‖sourceY3-z‖=‖sourceY3-partner3 z‖ := by
  rintro ⟨z,hz,hw,hplus,hminus⟩
  rw [sourceY3_norm] at hz hw
  have hbox := source_cube_coords hz hw
  have hbox' : ∀i,-1≤partner3 z i ∧ partner3 z i≤0 :=
    source_cube_coords hw (by rw [partner3_involution]; exact hz)
  rw [source_plus_formula z hbox,source_plus_formula (partner3 z) hbox',partner3_coord] at hplus
  rw [source_minus_formula z hbox,source_minus_formula (partner3 z) hbox',partner3_coord] at hminus
  have hz0 : z 0= -1/2 := by linarith
  have hz1 : z 1= -1/2 := by linarith
  have hw0 : partner3 z 0= -1/2 := by rw [partner3_coord,hz0]; norm_num
  have hw1 : partner3 z 1= -1/2 := by rw [partner3_coord,hz1]; norm_num
  have hz2 := source_last_coord hz hbox hz0 hz1
  have hw2 := source_last_coord hw hbox' hw0 hw1
  rw [partner3_coord,hz2] at hw2
  norm_num at hw2

end
end FochiViola
