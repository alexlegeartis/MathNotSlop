import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
namespace Branch

abbrev Node := List ℕ
abbrev Depth (n : ℕ) := {v : Node // v.length = n}
abbrev Hist (Θ : Type*) := Node → Θ

variable {Θ : Type*}

def pathLive (present : Θ → ℕ → Bool) (H : Hist Θ) (v : Node) : Node → Prop
  | [] => True
  | i::w => present (H v) i = true ∧ pathLive present H (v ++ [i]) w

def pathSum (weight : Θ → ℕ → ℝ) (H : Hist Θ) (v : Node) : Node → ℝ
  | [] => 0
  | i::w => weight (H v) i + pathSum weight H (v ++ [i]) w

/-- The strict-exceedance form of the maximum recursion, including possible
unattained suprema and absent children. -/
def Recursion (present : Θ → ℕ → Bool) (weight : Θ → ℕ → ℝ)
    (H : Hist Θ) (Z : Node → ℝ) : Prop :=
  ∀ v t, t < Z v ↔ ∃ i, present (H v) i = true ∧ t < weight (H v) i + Z (v ++ [i])

/-- Exact expansion to any finite depth, without a finite-offspring
assumption and without assuming a supremum is attained. -/
theorem expand {present : Θ → ℕ → Bool} {weight : Θ → ℕ → ℝ}
    {H : Hist Θ} {Z : Node → ℝ} (h : Recursion present weight H Z)
    (n : ℕ) (v : Node) (t : ℝ) :
    t < Z v ↔ ∃ w : Node, w.length = n ∧ pathLive present H v w ∧
      t < pathSum weight H v w + Z (v ++ w) := by
  induction n generalizing v t with
  | zero =>
    simp [pathLive,pathSum]
  | succ n ih =>
    rw [h v t]
    constructor
    · rintro ⟨i,hi,hx⟩
      have hh : t-weight (H v) i < Z (v++[i]) := by linarith
      obtain ⟨w,hw,hl,ht⟩ := (ih (v++[i]) _).1 hh
      refine ⟨i::w,by simp [hw],⟨hi,hl⟩,?_⟩
      simp only [pathSum,List.append_assoc,List.singleton_append] at ht ⊢
      linarith
    · rintro ⟨w,hw,hl,ht⟩
      cases w with
      | nil => simp at hw
      | cons i w =>
        have hw' : w.length=n := by simpa using hw
        obtain ⟨hi,hl'⟩ := hl
        have htail : t-weight (H v) i < pathSum weight H (v++[i]) w + Z ((v++[i])++w) := by
          simp only [pathSum,List.append_assoc,List.singleton_append] at ht ⊢
          linarith
        have HH := (ih (v++[i]) _).2 ⟨w,hw',hl',htail⟩
        exact ⟨i,hi,by linarith⟩

theorem path_congr {present : Θ → ℕ → Bool} {weight : Θ → ℕ → ℝ}
    {H G : Hist Θ} {n : ℕ}
    (h : ∀ v : Node, v.length < n → G v=H v)
    (v w : Node) (hv : v.length+w.length ≤ n) :
    (pathLive present G v w ↔ pathLive present H v w) ∧
      pathSum weight G v w=pathSum weight H v w := by
  induction w generalizing v with
  | nil => simp [pathLive,pathSum]
  | cons i w ih =>
    have hv' : (v++[i]).length+w.length ≤ n := by simp at hv ⊢; omega
    have hlen : v.length < n := by simp at hv; omega
    have hh := ih (v++[i]) hv'
    simp only [pathLive,pathSum,h v hlen,hh.1,hh.2,and_self]

section Measurable
variable [MeasurableSpace Θ]
variable {present : Θ → ℕ → Bool} {weight : Θ → ℕ → ℝ}

theorem pathLive_meas (hp : ∀ i, Measurable (fun θ => present θ i))
    (v w : Node) : MeasurableSet {H : Hist Θ | pathLive present H v w} := by
  induction w generalizing v with
  | nil => simp [pathLive]
  | cons i w ih =>
    exact (((hp i).comp (measurable_pi_apply v)) (measurableSet_singleton true)).inter (ih (v++[i]))

theorem pathSum_meas (hw : ∀ i, Measurable (fun θ => weight θ i))
    (v w : Node) : Measurable (fun H : Hist Θ => pathSum weight H v w) := by
  induction w generalizing v with
  | nil => exact measurable_const
  | cons i w ih => exact ((hw i).comp (measurable_pi_apply v)).add (ih (v++[i]))

/-- Boundary exceedance is an actual measurable event on the product
of the entire innovation history and the generation's mark vector. -/
def exceedSet (present : Θ → ℕ → Bool) (weight : Θ → ℕ → ℝ) (n : ℕ) (t : ℝ) :
    Set (Hist Θ × (Depth n → ℝ)) :=
  {z | ∃ v : Depth n, pathLive present z.1 [] v.val ∧
      t < pathSum weight z.1 [] v.val + z.2 v}

theorem exceedSet_meas (hp : ∀ i, Measurable (fun θ => present θ i))
    (hw : ∀ i, Measurable (fun θ => weight θ i)) (n : ℕ) (t : ℝ) :
    MeasurableSet (exceedSet present weight n t) := by
  have E : exceedSet present weight n t =
    ⋃ v : Depth n, {z : Hist Θ × (Depth n → ℝ) | pathLive present z.1 [] v.val ∧
        t < pathSum weight z.1 [] v.val + z.2 v} := by ext z; simp [exceedSet]
  rw [E]
  apply MeasurableSet.iUnion
  intro v
  exact ((pathLive_meas hp [] v.val).preimage measurable_fst).inter
    (measurableSet_lt measurable_const (((pathSum_meas hw [] v.val).comp measurable_fst).add
      ((measurable_pi_apply v).comp measurable_snd)))

noncomputable def coordEvent (present : Θ → ℕ → Bool) (weight : Θ → ℕ → ℝ)
    (H : Hist Θ) (n : ℕ) (t : ℝ) (v : Depth n) : Set ℝ := by
  classical
  exact if pathLive present H [] v.val then Ioi (t-pathSum weight H [] v.val) else ∅

theorem coordEvent_meas (H : Hist Θ) (n : ℕ) (t : ℝ) (v : Depth n) :
    MeasurableSet (coordEvent present weight H n t v) := by
  classical
  unfold coordEvent
  split_ifs <;> simp

theorem exceed_section (H : Hist Θ) (n : ℕ) (t : ℝ) :
    {z : Depth n → ℝ | (H,z) ∈ exceedSet present weight n t} =
      ⋃ v : Depth n, (fun z : Depth n → ℝ => z v) ⁻¹' coordEvent present weight H n t v := by
  classical
  ext z
  simp only [exceedSet,mem_ofPred_eq,mem_iUnion,mem_preimage,coordEvent]
  apply exists_congr
  intro v
  split_ifs with h
  · simp only [h,true_and,mem_Ioi]
    constructor <;> intro hh <;> linarith
  · simp [h]

end Measurable
end Branch
