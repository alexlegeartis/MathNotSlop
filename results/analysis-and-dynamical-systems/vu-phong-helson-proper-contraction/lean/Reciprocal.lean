import Fourier
open Filter Topology Set
namespace Helson
noncomputable section
lemma eval_summable (a : Wiener) {z : ℂ} (hz : z∈unitCircle) : Summable (fun n : ℤ => a.val n*z^n) := by
  apply a.property.of_norm_bounded
  intro n
  rw [norm_mul,norm_zpow]
  change ‖z‖=1 at hz
  rw [hz,one_zpow,mul_one]
def delta (k : ℤ) : Wiener := ⟨fun n => if n=k then 1 else 0, by
  simpa only [apply_ite,norm_one,norm_zero] using (hasSum_ite_eq k (1:ℝ)).summable⟩
def subW (a b : Wiener) : Wiener := ⟨fun n => a.val n-b.val n, (a.property.add b.property).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_sub_le _ _)⟩
def scaleW (c : ℂ) (a : Wiener) : Wiener := ⟨fun n => c*a.val n, by simpa only [norm_mul] using a.property.mul_left ‖c‖⟩
lemma eval_delta (k : ℤ) (z : ℂ) : eval (delta k) z=z^k := by
  simp [eval,delta,ite_mul]
lemma eval_sub (a b : Wiener) {z : ℂ} (hz : z∈unitCircle) : eval (subW a b) z = eval a z-eval b z := by
  unfold eval
  rw [← (eval_summable a hz).tsum_sub (eval_summable b hz)]
  apply tsum_congr; intro n; change (a.val n-b.val n)*z^n = _; ring
lemma eval_scale (c : ℂ) (a : Wiener) (z : ℂ) : eval (scaleW c a) z = c*eval a z := by
  unfold eval
  rw [← tsum_mul_left]
  apply tsum_congr; intro n; change (c*a.val n)*z^n = _; ring
lemma pair_delta (k : ℤ) (g : C0) : pair (delta k) g = g k := by
  rw [pair_apply]
  simp [delta,ite_mul]
lemma pair_sub (a b : Wiener) (g : C0) : pair (subW a b) g = pair a g-pair b g := by
  rw [pair_apply,pair_apply,pair_apply,← (pair_value_summable a g).tsum_sub (pair_value_summable b g)]
  apply tsum_congr; intro n; change (a.val n-b.val n)*g n = _; ring
lemma pair_scale (c : ℂ) (a : Wiener) (g : C0) : pair (scaleW c a) g = c*pair a g := by
  rw [pair_apply,pair_apply,← tsum_mul_left]
  apply tsum_congr; intro n; change (c*a.val n)*g n = _; ring
-- A standard smooth cutoff and absolute Fourier convergence yield this generic local reciprocal statement.
def LocalReciprocal : Prop := ∀ E : Set ℂ, IsCompact E → E ⊆ unitCircle → ∀ lam : ℂ, lam ∉ E →
  ∃ b : Wiener, ∃ O : Set ℂ, IsOpen O ∧ E ⊆ O ∧ ∀ z ∈ O∩unitCircle, (lam-z)*eval b z=1
lemma reciprocal_near (b : Wiener) {lam : ℂ} {E : Set ℂ} {O : Set ℂ} (hO : IsOpen O) (hE : E ⊆ O)
    (hb : ∀ z∈O∩unitCircle, (lam-z)*eval b z=1) : vanishesNear E (subW (subW (scaleW lam b) (translate 1 b)) (delta 0)) := by
  refine ⟨O,hO,hE,fun z hz => ?_⟩
  rw [eval_sub _ _ hz.2,eval_sub _ _ hz.2,eval_scale,eval_shift 1 _ hz.2,eval_delta,zpow_zero,zpow_one]
  have h := hb z hz
  linear_combination h
lemma reciprocal_pair (b : Wiener) {E : Set ℂ} {lam : ℂ} {g : C0} (hg : g∈suppSpace E)
    (hb : vanishesNear E (subW (subW (scaleW lam b) (translate 1 b)) (delta 0))) :
    lam*pair b g-pair b (shift 1 g)=g 0 := by
  have h := (mem_suppSpace E g).mp hg _ hb
  rw [pair_sub,pair_sub,pair_scale,← pair_shift,pair_delta] at h
  linear_combination h
end
end Helson
