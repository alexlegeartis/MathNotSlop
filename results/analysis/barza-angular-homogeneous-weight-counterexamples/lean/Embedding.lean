import RectangleComparison
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

/-- The nonnegative functions decreasing in each coordinate on Q. -/
def DecreasingFun (f:Point→ℝ) : Prop := AEMeasurable f (volume.restrict Q) ∧ (∀ z∈Q,0≤f z) ∧
  ∀ z∈Q,∀ y∈Q,y.1≤z.1 → y.2≤z.2 → f z≤f y

def weightedNorm (w f:Point→ℝ) (s:ℝ) : ℝ≥0∞ := (∫⁻ z in Q,ENNReal.ofReal ((f z)^s*w z))^(1/s)
def Embedding (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞) : Prop :=
  ∀ f:Point→ℝ,DecreasingFun f → weightedNorm u f q≤C*weightedNorm v f p

/-- Source Eq. (2), Bârza (2005), printed p.74 / PDF2, recalling Bârza–Persson–Soria
(2000). Its n=2 bounded-domain version follows by measure exhaustion, exactly
as stated in the paper. All test masses are finite and positive for Weight. -/
def BarzaEq2Prior : Prop :=
  ∀ (u v:Point→ℝ) (p q:ℝ) (C:ℝ≥0∞),Weight u → Weight v → 0<p → p≤q → C≠∞ →
    (C2 u v p q≤C ↔ Embedding u v p q C)

theorem finite_embedding_counterexamples (eq2:BarzaEq2Prior) {p q L:ℝ} (hp:0<p) (hpq:p≤q) (hL:0≤L) :
    ∃ M:ℝ,1≤M ∧
      Weight (uM (q/p) M) ∧ Weight (vM M) ∧
      Homogeneous (uM (q/p) M) (2*(q/p-1)) ∧ Homogeneous (vM M) 0 ∧
      (2*(q/p-1)+2)/q=(0+2)/p ∧
      A2 (uM (q/p) M) (vM M) p q ≤ C2 (uM (q/p) M) (vM M) p q ∧
      C2 (uM (q/p) M) (vM M) p q ≤ ENNReal.ofReal ((K (q/p))^(1/q)) ∧
      Embedding (uM (q/p) M) (vM M) p q (ENNReal.ofReal ((K (q/p))^(1/q))) ∧
      angularCriterion (uM (q/p) M) (vM M) p q ≠ ∞ ∧
      ENNReal.ofReal L < angularCriterion (uM (q/p) M) (vM M) p q := by
  obtain ⟨M,hM,hu,hv,hh,hh',hA,hC,hfin,hbig⟩:=finite_counterexamples hp hpq hL
  have sc:(2*(q/p-1)+2)/q=(0+2)/p := by field_simp [hp.ne',(hp.trans_le hpq).ne']; ring
  exact ⟨M,hM,hu,hv,hh,hh',sc,hA,hC,(eq2 _ _ _ _ _ hu hv hp hpq ENNReal.ofReal_ne_top).mp hC,hfin,hbig⟩

theorem infinite_embedding_counterexample (eq2:BarzaEq2Prior) :
    Weight (uPhi stair) ∧ Weight (vPhi stair) ∧
    (∀ z:Point,0<uPhi stair z ∧ 0<vPhi stair z) ∧
    Homogeneous (uPhi stair) 0 ∧ Homogeneous (vPhi stair) 0 ∧
    A2 (uPhi stair) (vPhi stair) 1 1≤C2 (uPhi stair) (vPhi stair) 1 1 ∧
    C2 (uPhi stair) (vPhi stair) 1 1≤2 ∧
    Embedding (uPhi stair) (vPhi stair) 1 1 2 ∧
    angularCriterion (uPhi stair) (vPhi stair) 1 1=∞ := by
  obtain ⟨hu,hv,hpos,hh,hh',hA,hC,hinf⟩:=infinite_counterexample
  exact ⟨hu,hv,hpos,hh,hh',hA,hC,(eq2 _ _ _ _ _ hu hv one_pos le_rfl (by norm_num)).mp hC,hinf⟩

end
end Barza
