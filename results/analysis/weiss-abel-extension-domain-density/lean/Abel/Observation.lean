import Abel.Generator

/-!
# The strong Abel extension

All observations use real parameters, and the supremum includes the whole ray.
-/

noncomputable section
open Set Filter Topology

namespace Abel
namespace C0.Ray

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : C0 X} {a : ℝ}
  (P : S.Ray a) (C : S.graph →L[ℝ] Y)

/-- The family whose strong limit defines the Abel extension, Weiss (5.8). -/
def F (s : ℝ) : X →L[ℝ] Y := s • C.comp (P.R s)

def domain : Submodule ℝ X where
  carrier := {x | ∃ y, Tendsto (fun s => P.F C s x) atTop (𝓝 y)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x z ⟨y, hy⟩ ⟨w, hw⟩
    exact ⟨y + w, by simpa only [map_add] using hy.add hw⟩
  smul_mem' := by
    rintro r x ⟨y, hy⟩
    exact ⟨r • y, by simpa only [map_smul] using hy.const_smul r⟩

/-- The norm in Weiss (5.9), evaluated on the strong domain. -/
def abelNorm (x : X) : ℝ := ‖x‖ + sSup ((fun s => ‖P.F C s x‖) '' Ici a)

lemma extends_op (z : S.graph) :
    Tendsto (fun s => P.F C s (S.j z)) atTop (𝓝 (C z)) := by
  simpa only [Function.comp_def, F, smul_apply,
    ContinuousLinearMap.comp_apply, map_smul] using
    (C.continuous.tendsto z).comp (P.graph_strong z)

theorem inclusion : Set.range S.j ⊆ P.domain C := by
  rintro _ ⟨z, rfl⟩
  exact ⟨C z, P.extends_op C z⟩

/-- The divided difference, written without division so it also holds on the diagonal. -/
lemma difference {s u : ℝ} (hs : a ≤ s) (hu : a ≤ u) (x : X) :
    |s - u| * ‖P.F C s (P.err x u)‖ = |s| * ‖P.F C s x - P.F C u x‖ := by
  have r := congrArg C (P.identity hu hs x)
  rw [map_smul, map_sub] at r
  have e : (u - s) • P.F C s (P.err x u) = s • (P.F C s x - P.F C u x) := by
    simp only [F, err, smul_apply, ContinuousLinearMap.comp_apply,
      map_sub, map_smul]
    calc
      _ = (s*u) • ((u-s) • C (P.R s (S.j (P.R u x)))) -
          (u-s) • s • C (P.R s x) := by module
      _ = _ := by rw [r]; module
  rw [abs_sub_comm, ← Real.norm_eq_abs, ← norm_smul, e, norm_smul, Real.norm_eq_abs]

/-- A single constant controls every observed resolvent before multiplication by s. -/
theorem F_bound [CompleteSpace X] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, a ≤ s → ∀ x, ‖P.F C s x‖ ≤ |s| * K * ‖x‖ := by
  obtain ⟨L, hL, h⟩ := P.uniform
  refine ⟨‖C‖ * L, by positivity, fun s hs x => ?_⟩
  change ‖s • C (P.R s x)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((P.R s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _)))
    (norm_nonneg _))) (abs_nonneg _)

/-- Finiteness of the supremum follows from (5.8). -/
theorem bounded [CompleteSpace X] {x : X} (hx : x ∈ P.domain C) :
    BddAbove ((fun s => ‖P.F C s x‖) '' Ici a) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hy.norm.eventually (gt_mem_nhds
    (show ‖y‖ < ‖y‖ + 1 by linarith)))
  obtain ⟨K, hK, h⟩ := P.F_bound C
  refine ⟨max ((|a| + |b|) * K * ‖x‖) (‖y‖ + 1), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total b s with hbs|hbs
  · exact (hb s hbs).le.trans (le_max_right _ _)
  have has : a ≤ s := hs
  have hab : |s| ≤ |a| + |b| := abs_le.mpr (by
    constructor <;> linarith [abs_nonneg a, abs_nonneg b, le_abs_self b, neg_le_abs a])
  exact (h s has x).trans (le_max_of_le_left (by gcongr))

end C0.Ray
end Abel
