import Layout
import Mathlib.Data.List.Nodup
open Finset
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E} (m : Marks G ι)
lemma right_nodup (Z : Layout m) (v : V) : (Z.right v).Nodup := by
  cases h : m.owner v with
  | none => simp [Z.empty_right v h]
  | some i =>
    have H := (layout_valid_some m Z h).1
    have H' := H.of_append_right
    exact (List.nodup_cons.mp H').2.of_append_left
lemma left_nodup (Z : Layout m) (v : V) : (Z.left v).Nodup := by
  cases h : m.owner v with
  | none => simpa [assembled,h] using (Z.valid v).1
  | some i => exact (layout_valid_some m Z h).1.of_append_left
lemma disjoint_sides (Z : Layout m) (v : V) :
    List.Disjoint (Z.left v) (Z.right v) := by
  cases h : m.owner v with
  | none => simp [Z.empty_right v h]
  | some i =>
    intro d hd hu
    exact (layout_valid_some m Z h).1.disjoint hd (by simp [hu])
lemma off_left_not_ab (Z : Layout m) {v : V} {i : ι} (h : m.owner v=some i) {d : Dart E}
    (hd : d∈Z.left v) : d≠m.a v ∧ d≠m.b v := by
  refine ⟨?_,?_⟩ <;> intro e
  · exact (layout_valid_some m Z h).1.disjoint hd (by simp [e])
  · exact (layout_valid_some m Z h).1.disjoint hd (by simp [e])
lemma off_right_not_ab (Z : Layout m) {v : V} {i : ι} (h : m.owner v=some i) {d : Dart E}
    (hd : d∈Z.right v) : d≠m.a v ∧ d≠m.b v := by
  have H := (List.nodup_cons.mp (layout_valid_some m Z h).1.of_append_right)
  exact ⟨fun e=>H.1 (by simp [←e,hd]),
    fun e=>H.2.disjoint hd (by simp [e])⟩
lemma side_cover (Z : Layout m) {v : V} {d : Dart E} {i : ι}
    (hv : m.owner v=some i) (hd : G.atv d=v) (ha : d≠m.a v) (hb : d≠m.b v) :
    d∈Z.left v ∨ d∈Z.right v := by
  have H := (layout_valid_some m Z hv).2 d |>.mpr hd
  simpa [ha,hb] using H

lemma local_row (Z : Layout m) (v : V) (i : ι) :
    localQ (ell G) (Z.rot.lists v) (m.c i)=
      if m.owner v=some i then tot (ell G) (Z.right v)+ell G (m.b v) else 0 := by
  by_cases hi : m.owner v=some i
  · rw [if_pos hi]
    change localQ (ell G) (assembled m v (Z.left v) (Z.right v)) (m.c i)=_
    rw [assembled_some m hi,local_append,local_cons,local_append]
    ext y
    have hL := local_zero_eval (ell G) (m.c i) (Z.left v) (fun d hd=>layout_off_left m Z hd i)
    have hR := local_zero_eval (ell G) (m.c i) (Z.right v) (fun d hd=>layout_off_right m Z hd i)
    have tL := tot_zero_eval (ell G) (m.c i) (Z.left v) (fun d hd=>layout_off_left m Z hd i)
    have tR := tot_zero_eval (ell G) (m.c i) (Z.right v) (fun d hd=>layout_off_right m Z hd i)
    simp [hL,hR,tL,tR,eval_a m hi,localQ]
  · rw [if_neg hi]
    apply local_zero_eval
    intro d hd
    have H := (Z.rot.valid v).2 d |>.mp hd
    rw [m.eval,H]; simp [hi]

def rightSet (Z : Layout m) (i : ι) : Finset (Dart E) :=
  Finset.univ.filter (fun d=>m.owner (G.atv d)=some i ∧ d∈Z.right (G.atv d))
lemma fiber_right (Z : Layout m) (i : ι) (v : V) :
    (rightSet m Z i).filter (fun d=>G.atv d=v) =
      if m.owner v=some i then (Z.right v).toFinset else ∅ := by
  ext d
  by_cases hd : G.atv d=v
  · simp [rightSet,hd]
    by_cases h : m.owner v=some i <;> simp [h]
  · have hn : d∉Z.right v := fun h=>hd (layout_right m Z h)
    simp [rightSet,hd,hn]
    by_cases h : m.owner v=some i <;> simp [h,hn]
lemma rightSum (Z : Layout m) (i : ι) :
    (∑ v, if m.owner v=some i then tot (ell G) (Z.right v) else 0) =
      ∑ d∈rightSet m Z i,ell G d := by
  rw [← Finset.sum_fiberwise_of_maps_to (t:=Finset.univ) (g:=G.atv)
    (fun _ _=>Finset.mem_univ _) (ell G)]
  apply Finset.sum_congr rfl
  intro v _
  rw [fiber_right m Z i v]
  by_cases h : m.owner v=some i
  · simp only [h,if_true]
    exact (List.sum_toFinset (ell G) (right_nodup m Z v)).symm
  · simp [h]
def baseRow (i : ι) : Cyc G→ₗ[K] K :=
  (∑ v, if m.owner v=some i then ell G (m.b v) else 0) +
    (∑ e, outer (ec G e) (ec G e)) (m.c i)
lemma row_eq (Z : Layout m) (i : ι) :
    B G Z.rot (m.c i)=baseRow m i+∑ d∈rightSet m Z i,ell G d := by
  unfold B baseRow
  simp only [LinearMap.add_apply,LinearMap.sum_apply]
  -- Keep the fixed edge contribution separate from the local sums.
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _=>local_row m Z v i)
  rw [H]
  simp_rw [show ∀ v, (if m.owner v=some i then tot (ell G) (Z.right v)+ell G (m.b v) else 0) =
      (if m.owner v=some i then tot (ell G) (Z.right v) else 0)+(if m.owner v=some i then ell G (m.b v) else 0)
      from fun v=>by split_ifs <;> simp]
  rw [Finset.sum_add_distrib,rightSum m Z i]
  abel

def mismatches (Z T : Layout m) (i : ι) : Finset (Dart E) :=
  (rightSet m Z i \ rightSet m T i) ∪ (rightSet m T i \ rightSet m Z i)
lemma mem_mismatch (Z T : Layout m) (i : ι) (d : Dart E) :
    d∈mismatches m Z T i ↔ (d∈rightSet m Z i ∧ d∉rightSet m T i) ∨ (d∈rightSet m T i ∧ d∉rightSet m Z i) := by
  simp [mismatches]
lemma sum_difference {D : Type*} [DecidableEq D] {X : Type*} [AddCommGroup X] [Module K X]
    (e : D → X→ₗ[K] K) (s t : Finset D) :
    (∑ d∈s,e d)+(∑ d∈t,e d)=∑ d∈(s \ t)∪(t \ s),e d := by
  classical
  have hS : Disjoint (s \ t) (s∩t) := by
    apply Finset.disjoint_left.mpr; intro d h1 h2
    exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  have hT : Disjoint (t \ s) (s∩t) := by
    apply Finset.disjoint_left.mpr; intro d h1 h2
    exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have h : Disjoint (s \ t) (t \ s) := by
    apply Finset.disjoint_left.mpr; intro d h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have eS : (s \ t)∪(s∩t)=s := by ext d; by_cases h:d∈t <;> simp [h]
  have eT : (t \ s)∪(s∩t)=t := by ext d; by_cases h:d∈s <;> simp [h,and_comm]
  have sumS : (∑ d∈s,e d)=(∑ d∈s \ t,e d)+(∑ d∈s∩t,e d) := by
    rw [←Finset.sum_union hS,eS]
  have sumT : (∑ d∈t,e d)=(∑ d∈t \ s,e d)+(∑ d∈s∩t,e d) := by
    rw [←Finset.sum_union hT,eT]
  rw [sumS,sumT,Finset.sum_union h]
  calc _ = ((∑ d∈s \ t,e d)+(∑ d∈t \ s,e d))+((∑ d∈s∩t,e d)+(∑ d∈s∩t,e d)) := by abel
       _ = _ := by rw [two_cancel,add_zero]

lemma row_difference (Z T : Layout m) (i : ι) :
    B G Z.rot (m.c i)+(∑ d∈mismatches m Z T i,ell G d) = B G T.rot (m.c i) := by
  rw [row_eq m Z i,row_eq m T i,mismatches,←sum_difference]
  calc _ = (baseRow m i+(∑ d∈rightSet m T i,ell G d))+((∑ d∈rightSet m Z i,ell G d)+(∑ d∈rightSet m Z i,ell G d)) := by abel
       _ = _ := by rw [two_cancel,add_zero]
end
end Interp
