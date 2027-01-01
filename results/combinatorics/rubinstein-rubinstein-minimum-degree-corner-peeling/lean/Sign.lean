import Geometry
import Shatter
namespace CornerPeeling
open Finset
noncomputable section

def pattern (x:Point) : Vertex := univ.filter (fun i=>0<x i)
lemma mem_pattern (x:Point) (i:Coord) : i∈pattern x ↔ 0<x i := by simp [pattern]

lemma ab_ne : a≠b := by decide +kernel
lemma shape_A {v:Vertex} : v∈A ↔ a∈v ∧ v⊆insert a P := by
  rw [mem_A]
  constructor
  · rintro ⟨U,hu,rfl⟩
    exact ⟨mem_insert_self _ _,insert_subset_insert _ hu⟩
  · rintro ⟨ha,hsub⟩
    refine ⟨v.erase a,?_,insert_erase ha⟩
    intro i hi
    rcases mem_insert.mp (hsub (mem_erase.mp hi).2) with he|hp
    · exact ((mem_erase.mp hi).1 he).elim
    · exact hp
lemma shape_B {v:Vertex} : v∈B ↔ b∈v ∧ v⊆insert b Q := by
  rw [mem_B]
  constructor
  · rintro ⟨U,hu,rfl⟩
    exact ⟨mem_insert_self _ _,insert_subset_insert _ hu⟩
  · rintro ⟨hb,hsub⟩
    refine ⟨v.erase b,?_,insert_erase hb⟩
    intro i hi
    rcases mem_insert.mp (hsub (mem_erase.mp hi).2) with he|hq
    · exact ((mem_erase.mp hi).1 he).elim
    · exact hq

theorem inside {x:Point} (hx:x∈K) : pattern x∈C := by
  rcases hx with ⟨h0,hp,hq⟩
  by_cases ha:0<x a
  · refine mem_C.mpr (Or.inr (Or.inl (shape_A.mpr ⟨(mem_pattern _ _).mpr ha,?_⟩)))
    intro i hi
    have H := (mem_pattern _ _).mp hi
    rcases parts i with h|h|rfl|rfl
    · exact mem_insert_of_mem h
    · have hq' := hq i h; linarith
    · exact mem_insert_self _ _
    · linarith
  by_cases hb:0<x b
  · refine mem_C.mpr (Or.inr (Or.inr (shape_B.mpr ⟨(mem_pattern _ _).mpr hb,?_⟩)))
    intro i hi
    have H := (mem_pattern _ _).mp hi
    rcases parts i with h|h|rfl|rfl
    · have hp' := hp i h; linarith
    · exact mem_insert_of_mem h
    · linarith
    · exact mem_insert_self _ _
  refine mem_C.mpr (Or.inl (eq_empty_iff_forall_notMem.mpr ?_))
  intro i hi
  have H := (mem_pattern _ _).mp hi
  rcases parts i with h|h|rfl|rfl
  · have hp' := hp i h; linarith
  · have hq' := hq i h; linarith
  · exact ha H
  · exact hb H

def emptyPoint : Point := fun i=>if i=a ∨ i=b then -1 else -2
lemma empty_a : emptyPoint a= -1 := by simp [emptyPoint]
lemma empty_b : emptyPoint b= -1 := by simp [emptyPoint]
lemma empty_other (i:Coord) (ha:i≠a) (hb:i≠b) : emptyPoint i= -2 := by simp [emptyPoint,ha,hb]
lemma empty_in_K : emptyPoint∈K := by
  change emptyPoint a+emptyPoint b<0 ∧ (∀ i∈P,emptyPoint i<emptyPoint a) ∧
    (∀ i∈Q,emptyPoint i<emptyPoint b)
  rw [empty_a,empty_b]
  refine ⟨by norm_num,?_,?_⟩
  · intro i hi
    rw [empty_other i (fun h=>a_not_P (h ▸ hi)) (fun h=>b_not_P (h ▸ hi))]; norm_num
  · intro i hi
    rw [empty_other i (fun h=>a_not_Q (h ▸ hi)) (fun h=>b_not_Q (h ▸ hi))]; norm_num
lemma empty_nonzero : ∀ i,emptyPoint i≠0 := by
  intro i; unfold emptyPoint; split <;> norm_num
lemma empty_pattern : pattern emptyPoint=∅ := by
  ext i; rw [mem_pattern]; unfold emptyPoint
  split <;> norm_num

/-- One witness formula for either choice of the positive marker. -/
def markPoint (m n:Coord) (R v:Vertex) : Point := fun i=>
  if i=m then 1 else if i=n then -2 else if i∈R then (if i∈v then 1/2 else -1) else -3

lemma mark_m (m n:Coord) (R v:Vertex) : markPoint m n R v m=1 := by simp [markPoint]
lemma mark_n (m n:Coord) (R v:Vertex) (hmn:m≠n) : markPoint m n R v n= -2 := by simp [markPoint,Ne.symm hmn]
lemma mark_R (m n:Coord) (R v:Vertex) {i:Coord} (hi:i∈R) (hm:m∉R) (hn:n∉R) :
    markPoint m n R v i=(if i∈v then 1/2 else -1) := by
  simp [markPoint,hi,show i≠m from fun h=>hm (h ▸ hi),show i≠n from fun h=>hn (h ▸ hi)]
lemma mark_S (m n:Coord) (R S v:Vertex) {i:Coord} (hi:i∈S) (hm:m∉S) (hn:n∉S) (hRS:Disjoint R S) :
    markPoint m n R v i= -3 := by
  simp [markPoint,show i∉R from fun h=>Finset.disjoint_left.mp hRS h hi,
    show i≠m from fun h=>hm (h ▸ hi),show i≠n from fun h=>hn (h ▸ hi)]

lemma marked_weights (m n:Coord) (R S v:Vertex)
    (hmn:m≠n) (hmR:m∉R) (hnR:n∉R) (hmS:m∉S) (hnS:n∉S) (hRS:Disjoint R S) :
    let x := markPoint m n R v
    x m+x n<0 ∧ (∀ i∈R,x i<x m) ∧ (∀ i∈S,x i<x n) := by
  dsimp only
  rw [mark_m,mark_n _ _ _ _ hmn]
  refine ⟨by norm_num,?_,?_⟩
  · intro i hi; rw [mark_R _ _ _ _ hi hmR hnR]; split <;> norm_num
  · intro i hi; rw [mark_S _ _ _ _ _ hi hmS hnS hRS]; norm_num
lemma marked_nonzero (m n:Coord) (R v:Vertex) : ∀ i,markPoint m n R v i≠0 := by
  intro i; unfold markPoint; split_ifs <;> norm_num

lemma marked_pattern (m n:Coord) (R v:Vertex) (hmn:m≠n) (hnR:n∉R)
    (hmv:m∈v) (hsub:v⊆insert m R) : pattern (markPoint m n R v)=v := by
  ext i; rw [mem_pattern]
  by_cases hm:i=m
  · subst i; rw [mark_m]; simp [hmv]
  by_cases hn:i=n
  · subst i
    have hnv:n∉v := by intro h; exact (mem_insert.mp (hsub h)).elim (Ne.symm hmn) hnR
    rw [mark_n _ _ _ _ hmn]; simp [hnv]
  by_cases hR:i∈R
  · by_cases hv:i∈v <;> norm_num [markPoint,hm,hn,hR,hv]
  · have hv:i∉v := by intro h; exact (mem_insert.mp (hsub h)).elim hm hR
    norm_num [markPoint,hm,hn,hR,hv]

def Realizes (L:Set Point) (D:Family) : Prop :=
  ∀ v:Vertex, v∈D ↔ ∃ x∈L, (∀ i,x i≠0) ∧ pattern x=v

theorem K_realizes : Realizes K C := by
  intro v
  constructor
  · intro hv
    rcases mem_C.mp hv with rfl|hA|hB
    · exact ⟨emptyPoint,empty_in_K,empty_nonzero,empty_pattern⟩
    · obtain ⟨ham,has⟩:=shape_A.mp hA
      refine ⟨markPoint a b P v,?_,marked_nonzero _ _ _ _,marked_pattern _ _ _ _ ab_ne b_not_P ham has⟩
      exact marked_weights a b P Q v ab_ne a_not_P b_not_P a_not_Q b_not_Q disj_PQ
    · obtain ⟨hbm,hbs⟩:=shape_B.mp hB
      refine ⟨markPoint b a Q v,?_,marked_nonzero _ _ _ _,marked_pattern _ _ _ _ (Ne.symm ab_ne) a_not_Q hbm hbs⟩
      have H := marked_weights b a Q P v (Ne.symm ab_ne) b_not_Q a_not_Q b_not_P a_not_P disj_PQ.symm
      exact ⟨by simpa [add_comm] using H.1,H.2.2,H.2.1⟩
  · rintro ⟨x,hx,_,rfl⟩
    exact inside hx
end
end CornerPeeling
