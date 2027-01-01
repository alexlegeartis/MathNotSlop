import Base
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
open Set Filter Complex
noncomputable section
namespace Stroethoff
def cayley (ζ z:ℂ) : ℂ := (ζ+z)/(ζ-z)
def atom (ζ z:ℂ) : ℂ := Complex.exp (-cayley ζ z)
lemma sub_ne {ζ z:ℂ} (hζ:‖ζ‖=1) (hz:z∈D) : ζ-z≠0 := by
  intro h; have he:=sub_eq_zero.mp h
  have H := (mem_D z).mp hz
  rw [←he,hζ] at H; exact (lt_irrefl _ H)
lemma cayley_re {ζ z:ℂ} (h:ζ-z≠0) :
    (cayley ζ z).re = (‖ζ‖^2-‖z‖^2)/‖ζ-z‖^2 := by
  unfold cayley
  rw [Complex.div_re,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring
lemma cayley_pos {ζ z:ℂ} (hζ:‖ζ‖=1) (hz:z∈D) : 0<(cayley ζ z).re := by
  rw [cayley_re (sub_ne hζ hz),hζ]
  have H:‖z‖<1 := (mem_D z).mp hz
  have h0:=norm_nonneg z
  exact div_pos (by nlinarith) (pow_pos (norm_pos_iff.mpr (sub_ne hζ hz)) 2)
lemma atom_analytic {ζ z:ℂ} (h:ζ-z≠0) : AnalyticAt ℂ (atom ζ) z := by
  have hs : AnalyticAt ℂ (fun w:ℂ=>ζ-w) z := analyticAt_const.sub analyticAt_id
  have ha : AnalyticAt ℂ (fun w:ℂ=>ζ+w) z := analyticAt_const.add analyticAt_id
  exact (ha.div hs h).neg.cexp'
lemma atom_cont {ζ z:ℂ} (h:ζ-z≠0) : ContinuousAt (atom ζ) z := (atom_analytic h).continuousAt
lemma atom_bound {ζ z:ℂ} (hζ:‖ζ‖=1) (hz:z∈D) : ‖atom ζ z‖≤1 := by
  unfold atom
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (cayley_pos hζ hz).le
def HAtom (ζ:ℂ) (hζ:‖ζ‖=1) : HInf :=
  fromAnalytic (atom ζ) (fun z hz=>atom_analytic (sub_ne hζ hz)) ⟨1,fun z hz=>atom_bound hζ hz⟩
@[simp] lemma HAtom_val (ζ:ℂ) (hζ) (z:Disk) : hv (HAtom ζ hζ) z=atom ζ z.val := rfl
lemma atom_deriv {ζ z:ℂ} (h:ζ-z≠0) :
    HasDerivAt (atom ζ) (atom ζ z * (-(2*ζ)/(ζ-z)^2)) z := by
  have ha : HasDerivAt (fun w:ℂ=>ζ+w) 1 z := by simpa [Pi.add_def,id] using! (hasDerivAt_const z ζ).add (hasDerivAt_id z)
  have hs : HasDerivAt (fun w:ℂ=>ζ-w) (-1) z := by simpa [Pi.sub_def,id] using! (hasDerivAt_const z ζ).sub (hasDerivAt_id z)
  have H := ((ha.div hs h).neg).cexp
  convert! H using 1 <;> try rfl
  all_goals simp only [atom,cayley,Function.comp_def,Pi.div_apply,Pi.neg_apply]
  all_goals ring
lemma atom_deriv_norm {ζ z:ℂ} (hζ:‖ζ‖=1) (hz:z∈D) :
    ‖deriv (atom ζ) z‖ = ‖atom ζ z‖*2/‖ζ-z‖^2 := by
  rw [(atom_deriv (sub_ne hζ hz)).deriv,norm_mul,norm_div,norm_neg,norm_mul,norm_pow,hζ]
  norm_num
  ring
end Stroethoff
