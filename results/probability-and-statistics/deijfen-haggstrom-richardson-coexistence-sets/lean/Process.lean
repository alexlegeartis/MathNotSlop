module
public import Graph
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
open scoped BigOperators
open Finset Set
namespace DH

/-- Deterministic record of one nonexplosive Richardson realization.
The local clock constraint and one actual predecessor are the elementary
event-by-event infection semantics, not an assumed layer-race rule. -/
structure Run (L : Segment→ℕ) (lam : ℝ) where
  rate_ge : 1≤lam
  seed : Vertex L→Option Bool
  seed_finite : {v | seed v≠none}.Finite
  seed_exists : ∃ v,seed v≠none
  weight : Edge L→ℝ
  positive : ∀ e,0<weight e
  time : Vertex L→ℝ
  color : Vertex L→Bool
  nonneg : ∀ v,0≤time v
  seed_time : ∀ v c,seed v=some c → time v=0 ∧ color v=c
  finite_early : ∀ t : ℝ,{v | time v≤t}.Finite
  bound_edge : ∀ e u v,Incident e u v → time v≤time u+weight e/rate lam (color u)
  pred_edge : ∀ v,seed v=none → ∃ e u, Incident e u v ∧
    color v=color u ∧ time v=time u+weight e/rate lam (color u)

variable {L : Segment→ℕ} {lam : ℝ} (R : Run L lam)

def atP (L : Segment→ℕ) (s : Segment) (k : ℕ) : Vertex L :=
  point L s (min k (L s)) (min_le_right _ _)
theorem atP_eq (s : Segment) {k : ℕ} (h : k≤L s) :
    atP L s k=point L s k h := by simp [atP,min_eq_left h]
@[simp] theorem atP_zero (L : Segment→ℕ) (s : Segment) : atP L s 0=.inl s.start := by simp [atP]
@[simp] theorem atP_last (hL : ∀ s,2≤L s) (s : Segment) : atP L s (L s)=.inl s.stop := by
  rw [atP_eq _ le_rfl,point_last _ hL]

namespace Run

def wAt (s : Segment) (k : ℕ) : ℝ :=
  if hk : k<L s then R.weight ⟨s,⟨k,hk⟩⟩ else 0
theorem wAt_pos (s : Segment) {k : ℕ} (hk : k<L s) : 0<R.wAt s k := by
  simp [wAt,hk,R.positive]
theorem wAt_nonneg (s : Segment) (k : ℕ) : 0≤R.wAt s k := by
  unfold wAt
  split_ifs with hk
  · exact (R.positive _).le
  · rfl
noncomputable def prefixWeight (s : Segment) (k : ℕ) : ℝ := ∑ j∈Finset.range k,R.wAt s j
noncomputable def raw (s : Segment) : ℝ := R.prefixWeight s (L s)
noncomputable def suffix (s : Segment) (k : ℕ) : ℝ := R.raw s-R.prefixWeight s k

theorem prefixWeight_succ (s : Segment) (k : ℕ) :
    R.prefixWeight s (k+1)=R.prefixWeight s k+R.wAt s k := Finset.sum_range_succ _ _
theorem prefixWeight_mono (s : Segment) {j k : ℕ} (h : j≤k) : R.prefixWeight s j≤R.prefixWeight s k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _=>R.wAt_nonneg s i)
theorem prefixWeight_nonneg (s : Segment) (k : ℕ) : 0≤R.prefixWeight s k :=
  Finset.sum_nonneg fun i _=>R.wAt_nonneg s i
theorem suffix_succ (s : Segment) (k : ℕ) :
    R.suffix s k=R.wAt s k+R.suffix s (k+1) := by
  unfold suffix
  rw [prefixWeight_succ]
  ring
theorem suffix_nonneg (s : Segment) {k : ℕ} (hk : k≤L s) : 0≤R.suffix s k :=
  sub_nonneg.mpr (R.prefixWeight_mono s hk)
theorem raw_pos (hL : ∀ s,2≤L s) (s : Segment) : 0<R.raw s := by
  unfold raw
  apply lt_of_lt_of_le (R.wAt_pos s (k:=0) (by have := hL s; omega))
  exact Finset.single_le_sum (f:=R.wAt s) (fun i _=>R.wAt_nonneg s i) (Finset.mem_range.mpr (by have := hL s; omega))

def Clear (s : Segment) : Prop := ∀ k,0<k → k<L s → R.seed (atP L s k)=none
def Forward (s : Segment) (k : ℕ) : Prop :=
  R.color (atP L s (k+1))=R.color (atP L s k) ∧
  R.time (atP L s (k+1))=R.time (atP L s k)+R.wAt s k/rate lam (R.color (atP L s k))
def Backward (s : Segment) (k : ℕ) : Prop :=
  R.color (atP L s k)=R.color (atP L s (k+1)) ∧
  R.time (atP L s k)=R.time (atP L s (k+1))+R.wAt s k/rate lam (R.color (atP L s (k+1)))

theorem forward_lt {s : Segment} {k : ℕ} (hk : k<L s) (h : R.Forward s k) :
    R.time (atP L s k)<R.time (atP L s (k+1)) := by
  rw [h.2]
  exact lt_add_of_pos_right _ (div_pos (R.wAt_pos s hk) (rate_pos R.rate_ge _))
theorem backward_lt {s : Segment} {k : ℕ} (hk : k<L s) (h : R.Backward s k) :
    R.time (atP L s (k+1))<R.time (atP L s k) := by
  rw [h.2]
  exact lt_add_of_pos_right _ (div_pos (R.wAt_pos s hk) (rate_pos R.rate_ge _))

theorem local_forward_bound (s : Segment) {k : ℕ} (hk : k<L s) :
    R.time (atP L s (k+1))≤R.time (atP L s k)+R.wAt s k/rate lam (R.color (atP L s k)) := by
  let e : Edge L := ⟨s,⟨k,hk⟩⟩
  have he : Incident e (atP L s k) (atP L s (k+1)) := by
    left
    simp [e,lo,hi,atP_eq _ hk.le,atP_eq _ hk]
  simpa [wAt,hk,e] using R.bound_edge e _ _ he
theorem local_backward_bound (s : Segment) {k : ℕ} (hk : k<L s) :
    R.time (atP L s k)≤R.time (atP L s (k+1))+R.wAt s k/rate lam (R.color (atP L s (k+1))) := by
  let e : Edge L := ⟨s,⟨k,hk⟩⟩
  have he : Incident e (atP L s (k+1)) (atP L s k) := by
    right
    simp [e,lo,hi,atP_eq _ hk.le,atP_eq _ hk]
  simpa [wAt,hk,e] using R.bound_edge e _ _ he

theorem inner_pred {s : Segment} (hclear : R.Clear s) {k : ℕ} (h0 : 0<k) (hk : k<L s) :
    R.Forward s (k-1) ∨ R.Backward s k := by
  obtain ⟨e,u,he,hc,ht⟩ := R.pred_edge _ (hclear k h0 hk)
  rw [atP_eq _ hk.le,point_inner _ _ h0 hk] at he
  rcases inner_incident h0 hk (incident_symm he) with ⟨hlt,heq,hu⟩|⟨heq,hu⟩
  · left
    subst e
    subst u
    unfold Forward
    rw [show k-1+1=k by omega]
    rw [atP_eq _ hlt.le,wAt,dif_pos hlt]
    exact ⟨hc,ht⟩
  · right
    subst e
    subst u
    unfold Backward
    rw [atP_eq _ hk,wAt,dif_pos hk]
    exact ⟨hc,ht⟩

theorem left_arrival {s : Segment} (hclear : R.Clear s) :
    ∀ k (hk : k<L s), R.Forward s k →
      R.color (atP L s (k+1))=R.color (atP L s 0) ∧
      R.time (atP L s (k+1))=R.time (atP L s 0)+R.prefixWeight s (k+1)/rate lam (R.color (atP L s 0)) := by
  intro k
  induction k with
  | zero =>
    intro hk h
    simpa [prefixWeight,Forward] using h
  | succ k ih =>
    intro hk h
    rcases R.inner_pred hclear (k:=k+1) (by omega) hk with hprev|hopp
    · have hp : R.Forward s k := by simpa using hprev
      obtain ⟨hc,ht⟩ := ih (by omega) hp
      refine ⟨h.1.trans hc,?_⟩
      rw [h.2,ht,hc,R.prefixWeight_succ s (k+1),add_div]
      ring
    · exact False.elim (lt_asymm (R.forward_lt hk h) (R.backward_lt hk hopp))

theorem right_arrival {s : Segment} (hclear : R.Clear s) :
    ∀ k (hk : k<L s), R.Backward s k →
      R.color (atP L s k)=R.color (atP L s (L s)) ∧
      R.time (atP L s k)=R.time (atP L s (L s))+R.suffix s k/rate lam (R.color (atP L s (L s))) := by
  have aux : ∀ d k, L s-k=d → ∀ hk : k<L s, R.Backward s k →
      R.color (atP L s k)=R.color (atP L s (L s)) ∧
      R.time (atP L s k)=R.time (atP L s (L s))+R.suffix s k/rate lam (R.color (atP L s (L s))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k he hk h
      by_cases hlast : k+1=L s
      · have hd : R.suffix s k=R.wAt s k := by
          rw [R.suffix_succ,hlast]
          simp [suffix,raw]
        rw [hd]
        simpa [Backward,hlast] using h
      · have hlt : k+1<L s := by omega
        rcases R.inner_pred hclear (k:=k+1) (by omega) hlt with hopp|hnext
        · have hf : R.Forward s k := by simpa using hopp
          exact False.elim (lt_asymm (R.forward_lt hk hf) (R.backward_lt hk h))
        · obtain ⟨hc,ht⟩ := ih (L s-(k+1)) (by omega) (k+1) rfl hlt hnext
          refine ⟨h.1.trans hc,?_⟩
          rw [h.2,ht,hc,R.suffix_succ s k,add_div]
          ring
  exact fun k hk h=>aux (L s-k) k rfl hk h

theorem interior_origin {s : Segment} (hclear : R.Clear s) {k : ℕ} (h0 : 0<k) (hk : k<L s) :
    (R.color (atP L s k)=R.color (atP L s 0) ∧
      R.time (atP L s k)=R.time (atP L s 0)+R.prefixWeight s k/rate lam (R.color (atP L s 0))) ∨
    (R.color (atP L s k)=R.color (atP L s (L s)) ∧
      R.time (atP L s k)=R.time (atP L s (L s))+R.suffix s k/rate lam (R.color (atP L s (L s)))) := by
  rcases R.inner_pred hclear h0 hk with h|h
  · left
    simpa [show k-1+1=k by omega] using R.left_arrival hclear (k-1) (by omega) h
  · exact Or.inr (R.right_arrival hclear k hk h)

end Run
#print axioms DH.Run.interior_origin
end DH
