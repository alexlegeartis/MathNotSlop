import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Literal Banach-space approximation and Hilbert numbers. We use zero-based
indices (the paper's j equals n+1), because the earlier Ullrich theorem
uses rank ≤ n. The Hilbert space is actual scalar ℓ² over ℕ, not a family
of abstract nonnegative sequences. -/

namespace Pietsch
noncomputable section
open scoped Cardinal ENNReal
universe u

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def residualSet (S : X →L[𝕜] Y) (n : ℕ) : Set ℝ :=
  {r | ∃ F : X →L[𝕜] Y, LinearMap.rank F.toLinearMap ≤ (n : Cardinal) ∧ r = ‖S-F‖}

def app (S : X →L[𝕜] Y) (n : ℕ) : ℝ := sInf (residualSet S n)

lemma residual_nonempty (S : X →L[𝕜] Y) (n : ℕ) : (residualSet S n).Nonempty := by
  refine ⟨‖S‖,0,?_,by simp⟩
  simp [LinearMap.rank_zero]

lemma residual_nonneg (S : X →L[𝕜] Y) (n : ℕ) :
    ∀ r ∈ residualSet S n, 0 ≤ r := by
  intro r ⟨F,_,h⟩
  rw [h];exact norm_nonneg _

lemma residual_bddBelow (S : X →L[𝕜] Y) (n : ℕ) : BddBelow (residualSet S n) :=
  ⟨0,residual_nonneg S n⟩

lemma app_nonneg (S : X →L[𝕜] Y) (n : ℕ) : 0 ≤ app S n :=
  le_csInf (residual_nonempty S n) (residual_nonneg S n)

lemma app_le_residual (S F : X →L[𝕜] Y) (n : ℕ)
    (h : LinearMap.rank F.toLinearMap ≤ (n : Cardinal)) : app S n ≤ ‖S-F‖ :=
  csInf_le (residual_bddBelow S n) ⟨F,h,rfl⟩

lemma app_le_norm (S : X →L[𝕜] Y) (n : ℕ) : app S n ≤ ‖S‖ := by
  simpa using app_le_residual S 0 n (by simp [LinearMap.rank_zero])

lemma app_antitone (S : X →L[𝕜] Y) : Antitone (app S) := by
  intro n m h
  apply le_csInf (residual_nonempty S n)
  intro r hr
  obtain ⟨F,hF,rfl⟩:=hr
  exact app_le_residual S F m (hF.trans (by exact_mod_cast h))

lemma map_zero_of_rank_zero (F : X →L[𝕜] Y) (h : LinearMap.rank F.toLinearMap ≤ 0) : F=0 := by
  have H : Module.rank 𝕜 (LinearMap.range F.toLinearMap) = 0 := le_antisymm h bot_le
  haveI : Subsingleton (LinearMap.range F.toLinearMap) := (rank_zero_iff).mp H
  ext x
  have eq : (⟨F x,⟨x,rfl⟩⟩ : LinearMap.range F.toLinearMap) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val eq

lemma app_zero_index (S : X →L[𝕜] Y) : app S 0 = ‖S‖ := by
  refine le_antisymm (app_le_norm S 0) ?_
  apply le_csInf (residual_nonempty S 0)
  intro r hr
  obtain ⟨F,h,rfl⟩:=hr
  have F0 : F=0:=map_zero_of_rank_zero F (by simpa using h)
  simp [F0]

/-- The actual, fixed infinite-dimensional Hilbert space in the definition. -/
abbrev L2 (𝕜 : Type u) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 2

def compressions (S : X →L[𝕜] Y) (n : ℕ) : Set ℝ :=
  {r | ∃ (A : L2 𝕜 →L[𝕜] X) (B : Y →L[𝕜] L2 𝕜),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ r = app (B.comp (S.comp A)) n}

def hilb (S : X →L[𝕜] Y) (n : ℕ) : ℝ := sSup (compressions S n)

lemma comp_nonempty (S : X →L[𝕜] Y) (n : ℕ) : (compressions S n).Nonempty := by
  exact ⟨app (0 : L2 𝕜 →L[𝕜] L2 𝕜) n,0,0,by simp,by simp,by simp⟩

lemma comp_nonneg (S : X →L[𝕜] Y) (n : ℕ) :
    ∀ r ∈ compressions S n, 0 ≤ r := by
  intro r hr
  obtain ⟨A,B,ha,hb,E⟩:=hr
  rw [E]
  exact app_nonneg _ _

lemma comp_le_norm (S : X →L[𝕜] Y) (n : ℕ) : ∀r∈compressions S n,r≤‖S‖ := by
  intro r hr
  obtain ⟨A,B,ha,hb,E⟩:=hr
  rw [E]
  calc
    _ ≤ ‖B.comp (S.comp A)‖ := app_le_norm _ _
    _ ≤ ‖B‖ * ‖S.comp A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B‖ * (‖S‖ * ‖A‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖S‖ * 1) := mul_le_mul hb (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) (by positivity) zero_le_one
    _ = ‖S‖ := by ring

lemma comp_bddAbove (S : X →L[𝕜] Y) (n : ℕ) : BddAbove (compressions S n) := ⟨‖S‖,comp_le_norm S n⟩

lemma hilb_nonneg (S : X →L[𝕜] Y) (n : ℕ) : 0 ≤ hilb S n := by
  obtain ⟨r,hr⟩:=comp_nonempty S n
  exact (comp_nonneg S n r hr).trans (le_csSup (comp_bddAbove S n) hr)

lemma hilb_le_norm (S : X →L[𝕜] Y) (n : ℕ) : hilb S n ≤ ‖S‖ :=
  csSup_le (comp_nonempty S n) (comp_le_norm S n)

lemma comp_le_hilb (S : X →L[𝕜] Y) (n : ℕ) (A : L2 𝕜 →L[𝕜] X)
    (B : Y →L[𝕜] L2 𝕜) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    app (B.comp (S.comp A)) n ≤ hilb S n :=
  le_csSup (comp_bddAbove S n) ⟨A,B,ha,hb,rfl⟩

lemma hilb_antitone (S : X →L[𝕜] Y) : Antitone (hilb S) := by
  intro n m h
  apply csSup_le (comp_nonempty S m)
  intro r hr
  obtain ⟨A,B,ha,hb,E⟩:=hr
  rw [E]
  exact (app_antitone _ h).trans (comp_le_hilb S n A B ha hb)

/-- Exact established published stronger inequality of Ullrich (arXiv
2608.05024v1, Lemmas 3–4 and the maximizing λ in the proof of Lemma 4).
This is an explicitly typed theorem input, not a postulated conclusion
of the present note. The literal contraction definitions above agree
with Ullrich §2. -/
def factor (n : ℕ) : ℝ := ((n : ℝ)+1)^(n+1)/(n:ℝ)^n
def UllrichBound (S : X →L[𝕜] Y) : Prop :=
  ∀ n : ℕ, app S n ≤ factor n * hilb S n

end
end Pietsch
