import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
open Set
namespace AK
noncomputable section
variable {X : Type*} [MetricSpace X]
/-- Polygonal route from x through the listed vertices to y. -/
def route (x : X) : List X → X → ℝ
  | [],y => dist x y
  | u::v,y => dist x u + route u v y
lemma route_nonneg (x : X) (w : List X) (y : X) : 0 ≤ route x w y := by
  induction w generalizing x with
  | nil => exact dist_nonneg
  | cons u v ih => exact add_nonneg dist_nonneg (ih u)
lemma route_ge_dist (x : X) (w : List X) (y : X) : dist x y ≤ route x w y := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons u v ih => exact (dist_triangle x u y).trans (add_le_add le_rfl (ih u))
lemma route_start (x z : X) (w : List X) (y : X) :
    route x w y ≤ dist x z + route z w y := by
  cases w with
  | nil => exact dist_triangle x z y
  | cons u v => simp only [route]; linarith [dist_triangle x z u]
lemma route_end (x : X) (w : List X) (z y : X) :
    route x w y ≤ route x w z + dist z y := by
  induction w generalizing x with
  | nil => exact dist_triangle x z y
  | cons u v ih => simp only [route]; linarith [ih u]
lemma route_sublist {v w : List X} (h : v.Sublist w) (x y : X) :
    route x v y ≤ route x w y := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | cons u h ih => exact (route_start x u _ y).trans (add_le_add le_rfl (ih u))
  | cons_cons u h ih => exact add_le_add le_rfl (ih u)
lemma route_split (x : X) (v w : List X) (z y : X) :
    route x (v++z::w) y=route x v z+route z w y := by
  induction v generalizing x with
  | nil => rfl
  | cons u v ih => simp only [List.cons_append,route,ih,add_assoc]
lemma route_local (x : X) (w : List X) (z : X) (hz : z∈w) :
    2*dist x z ≤ route x w x := by
  have split : ∃ v u, w = v ++ z::u := by
    induction w with
    | nil => simp at hz
    | cons t l ih =>
      rcases List.mem_cons.mp hz with he|hl
      · subst t
        exact ⟨[],l,rfl⟩
      · obtain ⟨v,u,hvu⟩ := ih hl
        exact ⟨t::v,u,by rw [hvu] <;> rfl⟩
  obtain ⟨v,u,rfl⟩ := split
  rw [route_split]
  linarith [route_ge_dist x v z,route_ge_dist z u x,dist_comm z x]
/-- A cycle through its listed vertices, starting at its first listed vertex. -/
def cycle : List X → ℝ
  | [] => 0
  | x::w => route x w x
lemma cycle_nonneg (w : List X) : 0 ≤ cycle w := by cases w <;> simp [cycle,route_nonneg]
lemma cycle_le_closed (w : List X) (z : X) : cycle w ≤ route z w z := by
  cases w with
  | nil => simp [cycle,route]
  | cons x v => simp only [cycle,route]; linarith [route_end x v z x,dist_comm z x]
lemma closed_le_cycle (x z : X) (w : List X) :
    route z (x::w) z ≤ cycle (x::w)+2*dist z x := by
  simp only [route,cycle]
  linarith [route_end x w x z,dist_comm x z]
lemma cycle_take (w : List X) (m : ℕ) : cycle (w.take m) ≤ cycle w := by
  cases w with
  | nil => simp [cycle]
  | cons x v => cases m with
    | zero => simpa [cycle] using cycle_nonneg (x::v)
    | succ m => simpa [cycle] using route_sublist (List.take_sublist m v) x x

def GoodList (S : Set X) (m : ℕ) (w : List X) : Prop :=
  w.length=m ∧ w.Nodup ∧ ∀ x∈w,x∈S
def CycleOK (S : Set X) (m : ℕ) (ell : ℝ) : Prop :=
  ∃ w, GoodList S m w ∧ cycle w ≤ ell
def AnchorOK (S : Set X) (z : X) (m : ℕ) (ell : ℝ) : Prop :=
  ∃ w, GoodList S m w ∧ route z w z ≤ ell
def OpenOK (S : Set X) (z : X) (m : ℕ) (ell : ℝ) : Prop :=
  ∃ w y, GoodList S m w ∧ route z w y ≤ ell
lemma good_mono {S T : Set X} {m : ℕ} {w : List X} (h : GoodList S m w) (hst : S⊆T) : GoodList T m w :=
  ⟨h.1,h.2.1,fun x hx => hst (h.2.2 x hx)⟩
lemma cycle_mono {S T : Set X} {m : ℕ} {a b : ℝ} (h : CycleOK S m a)
    (hst : S⊆T) (hab : a≤b) : CycleOK T m b := by
  obtain ⟨w,hw,hl⟩ := h
  exact ⟨w,good_mono hw hst,hl.trans hab⟩
lemma anchor_mono {S T : Set X} {m : ℕ} {z : X} {a b : ℝ} (h : AnchorOK S z m a)
    (hst : S⊆T) (hab : a≤b) : AnchorOK T z m b := by
  obtain ⟨w,hw,hl⟩ := h
  exact ⟨w,good_mono hw hst,hl.trans hab⟩
lemma anchor_open {S : Set X} {m : ℕ} {z : X} {a : ℝ} (h : AnchorOK S z m a) : OpenOK S z m a := by
  obtain ⟨w,hw,hl⟩ := h
  exact ⟨w,z,hw,hl⟩
lemma cycle_shortcut {S : Set X} {m k : ℕ} {ell : ℝ} (h : CycleOK S k ell) (hm : m≤k) : CycleOK S m ell := by
  obtain ⟨w,hw,hl⟩ := h
  refine ⟨w.take m,⟨?_,hw.2.1.sublist (List.take_sublist _ _),?_⟩,(cycle_take w m).trans hl⟩
  · simp [List.length_take,hw.1,min_eq_left hm]
  · intro x hx
    exact hw.2.2 x ((List.take_sublist m w).subset hx)
lemma anchor_cycle {S : Set X} {z : X} {m : ℕ} {ell : ℝ} (h : AnchorOK S z m ell) : CycleOK S m ell := by
  obtain ⟨w,hw,hl⟩ := h
  exact ⟨w,hw,(cycle_le_closed w z).trans hl⟩
lemma anchor_local {S : Set X} {z : X} {m : ℕ} {ell : ℝ} :
    AnchorOK S z m ell ↔ AnchorOK (S∩Metric.closedBall z (ell/2)) z m ell := by
  constructor
  · rintro ⟨w,hw,hl⟩
    refine ⟨w,⟨hw.1,hw.2.1,?_⟩,hl⟩
    intro u hu
    refine ⟨hw.2.2 u hu,?_⟩
    rw [Metric.mem_closedBall,dist_comm]
    linarith [route_local z w u hu]
  · intro h
    exact anchor_mono h inter_subset_left le_rfl
lemma cycle_cover {S C : Set X} {m : ℕ} {ell r : ℝ} {K : ℕ} (hm : 0<m)
    (z : Fin K → X) (hcover : ∀ x∈C, ∃ i, dist (z i) x≤r)
    (h : CycleOK (S∩C) m ell) : ∃ i, AnchorOK S (z i) m (ell+2*r) := by
  obtain ⟨w,hw,hl⟩ := h
  cases w with
  | nil => simp [GoodList] at hw; omega
  | cons x v =>
    obtain ⟨i,hi⟩ := hcover x ((hw.2.2 x (by simp)).2)
    exact ⟨i,x::v,good_mono hw inter_subset_left,(closed_le_cycle x (z i) v).trans (by linarith)⟩
end
end AK
