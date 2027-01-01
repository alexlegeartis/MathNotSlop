import Derivatives
import KernelIntegral
import Mathlib.Analysis.Convex.Deriv
open Set
namespace Matejicka
noncomputable section

lemma H_pos (P : Known) (s : ℝ) : 0 < H s :=
  mul_pos (Real.exp_pos s) (trigamma_pos P (Real.exp_pos s))

lemma F_strict (P : Known) : StrictMono F := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(F_deriv P s).deriv]
  exact H_pos P s

/-- Tangent lower bound on the positive-sign side. -/
theorem H_large (P : Known) {c s h : ℝ} (hc : J c=0)
    (hpos : ∀ x:ℝ, c < x → 0 < J x)
    (hh : 0 < h) (ha : c ≤ Real.exp s) :
    ((1+2*Real.exp (-h))/3)*H s ≤ H (s+h) := by
  let y:=Real.exp (-s)
  let z:=Real.exp (-(s+h))
  have hy : 0 < y := Real.exp_pos _
  have hz : 0 < z := Real.exp_pos _
  have hzy : z < y := Real.exp_lt_exp.mpr (by linarith)
  have he : z=y*Real.exp (-h) := by
    unfold z y
    rw [←Real.exp_add]
    congr 1
    ring
  have hi : 1/y=Real.exp s := by simp [y,Real.exp_neg,one_div]
  have J0 := J_nonneg hc hpos ha
  have E := G_slope_identity P hy
  rw [hi] at E
  have e : y*deriv G y ≤ (2/3:ℝ)*G y := by
    linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr J0) (show 0 ≤ 3*y by positivity)]
  have C := (G_convex P).slope_le_of_hasDerivAt hz hy hzy (G_deriv P hy)
  rw [slope_def_field,←(G_deriv P hy).deriv] at C
  have C' := (div_le_iff₀ (sub_pos.mpr hzy)).mp C
  have hd : 0 ≤ 1-Real.exp (-h) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have Q := mul_le_mul_of_nonneg_left e hd
  have C'' : G y-G z ≤ (1-Real.exp (-h))*(y*deriv G y) := by
    calc
      _ ≤ deriv G y*(y-z) := C'
      _ = _ := by rw [he]; ring
  rw [H_G,H_G]
  change ((1+2*Real.exp (-h))/3)*G y ≤ G z
  linarith [C'',Q]

/-- Passing pointwise derivative domination on the first half to the
corresponding two successive increments of F. -/
lemma increments_le (P : Known) {s h q : ℝ} (hh : 0 ≤ h)
    (Hq : ∀ t ∈ Icc s (s+h), H (t+h) ≤ q*H t) :
    F (s+h+h)-F (s+h) ≤ q*(F (s+h)-F s) := by
  let f (t : ℝ) := F (t+h)-q*F t
  have hd (t : ℝ) : HasDerivAt f (H (t+h)-q*H t) t := by
    unfold f
    convert ((F_deriv P (t+h)).comp t ((hasDerivAt_id' t).add_const h)).sub
      ((F_deriv P t).const_mul q) using 1 <;> first | rfl | ring
  have hm : AntitoneOn f (Icc s (s+h)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      linarith [Hq t (interior_subset ht)]
  have hs : s≤s+h := by linarith
  have H := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp [f] at H
  linarith

lemma increments_ge (P : Known) {s h q : ℝ} (hh : 0 ≤ h)
    (Hq : ∀ t ∈ Icc s (s+h), q*H t ≤ H (t+h)) :
    q*(F (s+h)-F s) ≤ F (s+h+h)-F (s+h) := by
  let f (t : ℝ) := F (t+h)-q*F t
  have hd (t : ℝ) : HasDerivAt f (H (t+h)-q*H t) t := by
    unfold f
    convert ((F_deriv P (t+h)).comp t ((hasDerivAt_id' t).add_const h)).sub
      ((F_deriv P t).const_mul q) using 1 <;> first | rfl | ring
  have hm : MonotoneOn f (Icc s (s+h)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      linarith [Hq t (interior_subset ht)]
  have hs : s≤s+h := by linarith
  have H := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp [f] at H
  linarith

end
end Matejicka
