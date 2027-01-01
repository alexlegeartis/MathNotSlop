import Mathlib.Tactic.Abel
import SmoothBase
import Mathlib.Analysis.Convex.Deriv
namespace Sakata
open Set
noncomputable section
variable {n : ℕ} {w e m : ℝ}
def Curved (K : Set (X n)) : Prop := ∃ F : X n → ℝ,
    ContDiff ℝ ((⊤:ENat):WithTop ENat) F ∧ K = {x | F x ≤ 1} ∧
    (∀ x, F x = 1 → fderiv ℝ F x ≠ 0) ∧
    (∀ x v, v ≠ 0 → ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s : ℝ => F (x+s•v)) (d t) t) ∧
      ∃ q, HasDerivAt d q 0 ∧ 0 < q)

lemma lineData (w e m : ℝ) (x v : X n) :
    ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (fun s : ℝ => smoothFn w e m (x+s•v)) (d t) t) ∧
      (∀ t, ∃ q, HasDerivAt d q t ∧ 2*(sq v/m) ≤ q) ∧
      smoothFn w e m x + d 0 + sq v/m ≤ smoothFn w e m (x+v) := by
  let a := fun i : Facet n => m*ell w e i x
  let b := fun i : Facet n => m*(ell w e i v-ell w e i 0)
  let C := sq (x-center n)/m
  let B := (sq (x-center n+v)-sq (x-center n)-sq v)/m
  have line : (fun s : ℝ => smoothFn w e m (x+s•v)) = softLine a b C B (sq v/m) :=
    funext (smooth_line w e m x v)
  refine ⟨softSlope a b B (sq v/m), ?_, softSlope_deriv a b B (sq v/m), ?_⟩
  · rw [line]
    exact softLine_deriv a b C B (sq v/m)
  · have h := softLine_support a b C B (sq v/m)
    rw [← line] at h
    simpa only [zero_smul,add_zero,one_smul] using h

lemma smooth_regular (hm : 0<m) (hc : smoothFn w e m (center n)<1) :
    Curved (smoothBody n w e m) := by
  refine ⟨smoothFn w e m, smoothFn_diff w e m,rfl,?_,?_⟩
  · intro x hx hz
    let v := center n - x
    obtain ⟨d,hd,_,hs⟩ := lineData w e m x v
    have ht : HasDerivAt (fun s : ℝ => x+s•v) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have hf : HasFDerivAt (smoothFn w e m) (0 : X n →L[ℝ] ℝ) x := by
      rw [← hz]
      exact ((smoothFn_diff w e m).differentiable (by simp) x).hasFDerivAt
    have h0 := (hd 0).unique (hf.comp_hasDerivAt_of_eq 0 ht (by simp))
    have dd : d 0 = 0 := by simpa using h0
    rw [show x+v = center n by unfold v; abel,dd,hx] at hs
    linarith [div_nonneg (sq_nonneg v) hm.le]
  · intro x v hv
    obtain ⟨d,hd,hdd,_⟩ := lineData w e m x v
    obtain ⟨q,hq,hl⟩ := hdd 0
    exact ⟨d,hd,q,hq,lt_of_lt_of_le (mul_pos (by norm_num) (div_pos (sq_pos hv) hm)) hl⟩

lemma smooth_convex (n : ℕ) (w e : ℝ) (hm : 0<m) : Convex ℝ (smoothBody n w e m) := by
  intro x hx y hy a b ha hb hab
  change smoothFn w e m x ≤ 1 at hx
  change smoothFn w e m y ≤ 1 at hy
  let g := fun s : ℝ => smoothFn w e m (x+s•(y-x))
  obtain ⟨d,hd,hdd,_⟩ := lineData w e m x (y-x)
  have dg : deriv g = d := funext fun t => (hd t).deriv
  have cv : ConvexOn ℝ univ g := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · rw [dg]
      intro t _
      obtain ⟨q,hq,_⟩ := hdd t
      exact hq.differentiableAt.differentiableWithinAt
    intro t _
    obtain ⟨q,hq,hl⟩ := hdd t
    change 0 ≤ deriv (deriv g) t
    rw [dg,hq.deriv]
    exact le_trans (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hm.le)) hl
  have h := cv.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  have eq : x+b•(y-x) = a•x+b•y := by
    rw [smul_sub,show a = 1-b by linarith,sub_smul,one_smul]
    abel
  simp only [g,smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,one_smul,add_zero,
    show x+(y-x)=y by abel,eq] at h
  change smoothFn w e m (a•x+b•y) ≤ 1
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb])
end
end Sakata
