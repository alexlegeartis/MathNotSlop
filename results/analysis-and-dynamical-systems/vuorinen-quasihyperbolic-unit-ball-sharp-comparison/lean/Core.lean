import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
open Set MeasureTheory Filter
open scoped Topology Interval
namespace QHyp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A rectifiable path represented on a finite parameter interval, with speed at most one.
The weighted time cost gives exactly the usual length-metric infimum by arc length. -/
structure Path (δ : E→ℝ) (x y : E) where
  T : ℝ
  γ : ℝ→E
  hT : 0≤T
  start : γ 0=x
  finish : γ T=y
  lip : LipschitzOnWith 1 γ (Icc 0 T)
  inside : ∀ s ∈ Icc 0 T, 0<δ (γ s)
noncomputable def cost {δ : E→ℝ} {x y : E} (p : Path δ x y) : ℝ :=
  ∫ s in 0..p.T, (δ (p.γ s))⁻¹
noncomputable def k (δ : E→ℝ) (x y : E) : ℝ := sInf (range (cost (δ:=δ) (x:=x) (y:=y)))
theorem Path.left_pos {δ : E→ℝ} {x y : E} (p : Path δ x y) : 0<δ x := by
  rw [←p.start]; exact p.inside 0 ⟨le_rfl,p.hT⟩
theorem Path.right_pos {δ : E→ℝ} {x y : E} (p : Path δ x y) : 0<δ y := by
  rw [←p.finish]; exact p.inside p.T ⟨p.hT,le_rfl⟩
theorem Path.dist_le_T {δ : E→ℝ} {x y : E} (p : Path δ x y) : ‖x-y‖≤p.T := by
  have H := p.lip.dist_le_mul 0 (show 0 ∈ Icc 0 p.T from ⟨le_rfl,p.hT⟩)
    p.T (show p.T ∈ Icc 0 p.T from ⟨p.hT,le_rfl⟩)
  simpa [p.start,p.finish,dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg p.hT,abs_neg] using H
theorem cost_integrable {δ : E→ℝ} {x y : E} (p : Path δ x y) (hc : Continuous δ) :
    IntervalIntegrable (fun s => (δ (p.γ s))⁻¹) volume 0 p.T :=
  ((hc.continuousOn.comp p.lip.continuousOn (mapsTo_univ _ _)).inv₀
    (fun s hs => (p.inside s hs).ne')).intervalIntegrable_of_Icc p.hT
theorem cost_nonneg {δ : E→ℝ} {x y : E} (p : Path δ x y) : 0≤cost p := by
  exact intervalIntegral.integral_nonneg p.hT (fun s hs => inv_nonneg.mpr (p.inside s hs).le)
theorem costs_bdd {δ : E→ℝ} {x y : E} :
    BddBelow (range (cost (δ:=δ) (x:=x) (y:=y))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨p,rfl⟩; exact cost_nonneg p
theorem k_le {δ : E→ℝ} {x y : E} (p : Path δ x y) : k δ x y ≤ cost p :=
  csInf_le costs_bdd ⟨p,rfl⟩
theorem le_k {δ : E→ℝ} {x y : E} (p : Path δ x y) {a : ℝ}
    (H : ∀ q : Path δ x y, a≤cost q) : a≤k δ x y := by
  exact le_csInf ⟨cost p,⟨p,rfl⟩⟩ (by rintro _ ⟨q,rfl⟩; exact H q)
theorem k_nonneg {δ : E→ℝ} {x y : E} (p : Path δ x y) : 0≤k δ x y := le_k p cost_nonneg
def Path.constant {δ : E→ℝ} {x : E} (hx : 0<δ x) : Path δ x x where
  T := 0
  γ := fun _ => x
  hT := le_rfl
  start := rfl
  finish := rfl
  lip := by apply LipschitzOnWith.of_dist_le_mul; intro a ha b hb; simp
  inside := fun _ _ => hx
theorem k_self {δ : E→ℝ} {x : E} (hx : 0<δ x) : k δ x x=0 := by
  apply le_antisymm (k_le (Path.constant hx) |>.trans_eq (by simp [cost,Path.constant])) (k_nonneg (Path.constant hx))
def Path.reverse {δ : E→ℝ} {x y : E} (p : Path δ x y) : Path δ y x where
  T := p.T
  γ := fun s => p.γ (p.T-s)
  hT := p.hT
  start := by simp [p.finish]
  finish := by simp [p.start]
  lip := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have H := p.lip.dist_le_mul (p.T-a)
      (show p.T-a ∈ Icc 0 p.T from ⟨by linarith [ha.2],by linarith [ha.1]⟩)
      (p.T-b) (show p.T-b ∈ Icc 0 p.T from ⟨by linarith [hb.2],by linarith [hb.1]⟩)
    rw [Real.dist_eq,show p.T-a-(p.T-b)=-(a-b) by ring,abs_neg] at H
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using H
  inside := fun s hs => p.inside _ ⟨by linarith [hs.2],by linarith [hs.1]⟩
theorem reverse_cost {δ : E→ℝ} {x y : E} (p : Path δ x y) : cost p.reverse=cost p := by
  unfold cost Path.reverse
  dsimp only
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => (δ (p.γ s))⁻¹)]
  simp
theorem k_symm {δ : E→ℝ} {x y : E} (p : Path δ x y) : k δ x y=k δ y x := by
  apply le_antisymm
  · apply le_k p.reverse
    intro q; rw [←reverse_cost q]; exact k_le q.reverse
  · apply le_k p
    intro q; rw [←reverse_cost q]; exact k_le q.reverse
end QHyp
