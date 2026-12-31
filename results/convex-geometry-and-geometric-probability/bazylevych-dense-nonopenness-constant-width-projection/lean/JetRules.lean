import Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def D2 (f : E→ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

structure JetBound (f : E→ℝ) (x : E) (a b c : ℝ) : Prop where
  val : |f x|≤a
  first : ‖fderiv ℝ f x‖≤b
  second : ‖D2 f x‖≤c

lemma JetBound.mono {f : E→ℝ} {x : E} {a b c A B C : ℝ}
    (h : JetBound f x a b c) (ha : a≤A) (hb : b≤B) (hc : c≤C) :
    JetBound f x A B C := ⟨h.val.trans ha,h.first.trans hb,h.second.trans hc⟩

lemma JetBound.nonneg {f : E→ℝ} {x : E} {a b c : ℝ}
    (h : JetBound f x a b c) : 0≤a ∧ 0≤b ∧ 0≤c :=
  ⟨(abs_nonneg _).trans h.val,(norm_nonneg _).trans h.first,(norm_nonneg (D2 f x)).trans h.second⟩

lemma d2_add {f g : E→ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    D2 (fun z=>f z+g z) x=D2 f x+D2 g x := by
  have he : fderiv ℝ (fun z=>f z+g z) =ᶠ[𝓝 x] fun z=>fderiv ℝ f z+fderiv ℝ g z := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with z hz hz'
    exact fderiv_fun_add (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num))
  unfold D2
  rw [he.fderiv_eq, fderiv_fun_add
    ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))]

lemma jet_add {f g : E→ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {a b c A B C : ℝ} (h : JetBound f x a b c) (h' : JetBound g x A B C) :
    JetBound (fun z=>f z+g z) x (a+A) (b+B) (c+C) := by
  refine ⟨(abs_add_le ..).trans (add_le_add h.val h'.val),?_,?_⟩
  · rw [fderiv_fun_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    exact (norm_add_le ..).trans (add_le_add h.first h'.first)
  · rw [d2_add hf hg]
    exact (norm_add_le (D2 f x) (D2 g x)).trans (add_le_add h.second h'.second)

lemma d2_mul {f g : E→ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    D2 (fun z=>f z*g z) x =
      (f x • D2 g x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
      (g x • D2 f x + (fderiv ℝ g x).smulRight (fderiv ℝ f x)) := by
  have he : fderiv ℝ (fun z=>f z*g z) =ᶠ[𝓝 x] fun z=>f z • fderiv ℝ g z+g z • fderiv ℝ f z := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with z hz hz'
    exact fderiv_fun_mul (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num))
  have hf1 := hf.differentiableAt (by norm_num)
  have hg1 := hg.differentiableAt (by norm_num)
  have hf2 := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 := (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hfg : DifferentiableAt ℝ (fun z=>f z • fderiv ℝ g z) x := hf1.smul hg2
  have hgf : DifferentiableAt ℝ (fun z=>g z • fderiv ℝ f z) x := hg1.smul hf2
  unfold D2
  rw [he.fderiv_eq, fderiv_fun_add hfg hgf,
    fderiv_fun_smul hf1 hg2, fderiv_fun_smul hg1 hf2]

lemma jet_mul {f g : E→ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {a b c A B C : ℝ} (h : JetBound f x a b c) (h' : JetBound g x A B C) :
    JetBound (fun z=>f z*g z) x (a*A) (a*B+A*b) (a*C+2*b*B+A*c) := by
  obtain ⟨ha,hb,hc⟩ := h.nonneg
  obtain ⟨hA,hB,hC⟩ := h'.nonneg
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul h.val h'.val (abs_nonneg _) ha
  · rw [fderiv_fun_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    calc
      _ ≤ ‖f x • fderiv ℝ g x‖+‖g x • fderiv ℝ f x‖ := norm_add_le .. 
      _ = |f x| * ‖fderiv ℝ g x‖+|g x| * ‖fderiv ℝ f x‖ := by simp [norm_smul,Real.norm_eq_abs]
      _ ≤ _ := add_le_add (mul_le_mul h.val h'.first (norm_nonneg _) ha)
        (mul_le_mul h'.val h.first (norm_nonneg _) hA)
  · rw [d2_mul hf hg]
    calc
      _ ≤ (‖f x • D2 g x‖+‖(fderiv ℝ f x).smulRight (fderiv ℝ g x)‖) +
           (‖g x • D2 f x‖+‖(fderiv ℝ g x).smulRight (fderiv ℝ f x)‖) :=
        (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_add_le _ _) (ContinuousLinearMap.opNorm_add_le _ _))
      _ ≤ (|f x| * ‖D2 g x‖+‖fderiv ℝ f x‖*‖fderiv ℝ g x‖) +
           (|g x| * ‖D2 f x‖+‖fderiv ℝ g x‖*‖fderiv ℝ f x‖) := by
        rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply]
        exact add_le_add
          (add_le_add (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (f x) (D2 g x)) le_rfl)
          (add_le_add (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (g x) (D2 f x)) le_rfl)
      _ ≤ (a*C+b*B)+(A*c+B*b) := add_le_add
        (add_le_add (mul_le_mul h.val h'.second (norm_nonneg (D2 g x)) ha)
          (mul_le_mul h.first h'.first (norm_nonneg _) hb))
        (add_le_add (mul_le_mul h'.val h.second (norm_nonneg (D2 f x)) hA)
          (mul_le_mul h'.first h.first (norm_nonneg _) hB))
      _ = _ := by ring

lemma const_jet (c : ℝ) (x : E) : JetBound (fun _ : E=>c) x |c| 0 0 := by
  refine ⟨le_rfl,by rw [fderiv_const_apply,norm_zero],?_⟩
  simp [D2,fderiv_const_apply,ContinuousLinearMap.opNorm_zero]

lemma clm_jet (l : E→L[ℝ] ℝ) (x : E) :
    JetBound (fun w=>l w) x (‖l‖*‖x‖) ‖l‖ 0 := by
  have hD : fderiv ℝ (fun w=>l w) = fun _=>l :=
    funext fun _ => l.hasFDerivAt.fderiv
  refine ⟨?_,?_,?_⟩
  · simpa [Real.norm_eq_abs] using l.le_opNorm x
  · rw [hD]
  · simp [D2,hD,fderiv_const_apply,ContinuousLinearMap.opNorm_zero]

end Baz
