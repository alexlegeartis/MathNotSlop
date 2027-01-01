import CZero
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
open Filter Topology Set
namespace Helson
noncomputable section
abbrev Wiener := {a : ℤ → ℂ // Summable (fun n => ‖a n‖)}
def unitCircle : Set ℂ := {z | ‖z‖=1}
def eval (a : Wiener) (z : ℂ) : ℂ := ∑' n : ℤ, a.val n * z^n
def vanishesNear (E : Set ℂ) (a : Wiener) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ E ⊆ O ∧ ∀ z ∈ O ∩ unitCircle, eval a z=0
def isHelson (E : Set ℂ) : Prop := IsCompact E ∧ E ⊆ unitCircle ∧
  ∀ f : E → ℂ, Continuous f → ∃ a : Wiener, ∀ z : E, eval a z.val = f z
lemma coord_norm (n : ℤ) : ‖coord n‖ ≤ 1 :=
  (coord n).opNorm_le_bound zero_le_one fun g => by simpa using coord_le g n
lemma pair_summable (a : Wiener) : Summable (fun n => a.val n • coord n) := by
  refine Summable.of_norm_bounded (f:=fun n : ℤ => a.val n • coord n) (g:=fun n=>‖a.val n‖) a.property ?_
  intro n
  calc
    ‖a.val n • coord n‖ ≤ ‖a.val n‖*‖coord n‖ := ContinuousLinearMap.opNorm_smul_le (a.val n) (coord n)
    _ ≤ ‖a.val n‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (coord_norm n) (norm_nonneg (a.val n))
def pair (a : Wiener) : C0 →L[ℂ] ℂ := ∑' n : ℤ, a.val n • coord n
lemma pair_apply (a : Wiener) (g : C0) : pair a g=∑' n : ℤ, a.val n * g n := by
  unfold pair
  change ContinuousLinearMap.apply ℂ ℂ g (∑' n : ℤ, a.val n • coord n) = _
  rw [ContinuousLinearMap.map_tsum _ (pair_summable a)]
  rfl
lemma pair_value_summable (a : Wiener) (g : C0) : Summable (fun n => a.val n*g n) := by
  apply (a.property.mul_right ‖g‖).of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (coord_le g n) (norm_nonneg _)
def suppSpace (E : Set ℂ) : Submodule ℂ C0 := ⨅ a : {a : Wiener // vanishesNear E a}, (pair a.val).ker
lemma mem_suppSpace (E : Set ℂ) (g : C0) : g ∈ suppSpace E ↔ ∀ a : Wiener, vanishesNear E a → pair a g=0 := by
  rw [suppSpace,Submodule.mem_iInf]
  constructor
  · intro h a ha; exact h ⟨a,ha⟩
  · intro h a; exact h a.val a.property
lemma supp_closed (E : Set ℂ) : IsClosed (suppSpace E : Set C0) := by
  rw [suppSpace,Submodule.coe_iInf]
  exact isClosed_iInter fun a => (pair a.val).isClosed_ker
def addInd (k : ℤ) : ℤ ≃ ℤ :=
 { toFun := fun n => n+k, invFun := fun n => n-k,
   left_inv := fun n => add_sub_cancel_right n k,
   right_inv := fun n => sub_add_cancel n k }
@[simp] lemma addInd_apply (k n : ℤ) : addInd k n = n+k := rfl
@[simp] lemma addInd_symm_apply (k n : ℤ) : (addInd k).symm n=n-k := rfl
def translate (k : ℤ) (a : Wiener) : Wiener :=
  ⟨fun n => a.val (n-k), (addInd k).symm.summable_iff.mpr a.property⟩
lemma eval_shift (k : ℤ) (a : Wiener) {z : ℂ} (hz : z ∈ unitCircle) : eval (translate k a) z = z^k * eval a z := by
  have hz0 : z ≠ 0 := by intro h; simp [unitCircle,h] at hz
  unfold eval
  rw [← (addInd k).tsum_eq (fun n => (translate k a).val n*z^n)]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  change a.val (n+k-k)*z^(n+k)=z^k*(a.val n*z^n)
  rw [add_sub_cancel_right,zpow_add₀ hz0]
  ring
lemma translate_near {E : Set ℂ} (k : ℤ) (a : Wiener) (h : vanishesNear E a) : vanishesNear E (translate k a) := by
  obtain ⟨O,hO,hE,hz⟩ := h
  exact ⟨O,hO,hE,fun z hz' => by rw [eval_shift k a hz'.2,hz z hz',mul_zero]⟩
lemma pair_shift (a : Wiener) (k : ℤ) (g : C0) : pair a (shift k g) = pair (translate k a) g := by
  rw [pair_apply,pair_apply,← (addInd k).tsum_eq (fun n => (translate k a).val n*g n)]
  apply tsum_congr
  intro n
  change a.val n*g (n+k)=a.val (n+k-k)*g (n+k)
  rw [add_sub_cancel_right]
lemma shift_support {E : Set ℂ} (k : ℤ) {g : C0} (hg : g ∈ suppSpace E) : shift k g ∈ suppSpace E := by
  rw [mem_suppSpace] at hg ⊢
  intro a ha
  rw [pair_shift]
  exact hg _ (translate_near k a ha)
end
end Helson
