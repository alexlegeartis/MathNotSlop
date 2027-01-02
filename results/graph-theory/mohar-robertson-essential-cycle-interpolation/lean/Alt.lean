import Model
import Mathlib.Data.List.Nodup
namespace Interp
open Finset
noncomputable section
variable {D X : Type*} [AddCommGroup X] [Module K X]
lemma diag_perm (e : D → X →ₗ[K] K) (x : X) {L M : List D} (p : L.Perm M) :
    localQ e L x x = localQ e M x x := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [local_cons,LinearMap.add_apply,outer_apply,tot_perm e p,ih]
  | swap a b t => simp only [local_cons,tot_cons,LinearMap.add_apply,outer_apply];ring
  | trans _ _ h k => exact h.trans k
lemma flat_local {I : Type*} (e : D → X →ₗ[K] K) (L : I → List D)
    (h : ∀ i, tot e (L i)=0) (t : List I) :
    localQ e (t.flatMap L) = (t.map fun i => localQ e (L i)).sum := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,local_append,h,ih,List.map_cons,List.sum_cons]
    ext x y; simp
lemma flat_enum {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq D] [Fintype D]
    (L : I → List D) (f : D → I) (h : ∀ i, (L i).Nodup ∧ ∀ d, d ∈ L i ↔ f d=i) :
    ((univ : Finset I).toList.flatMap L).Perm (univ : Finset D).toList := by
  refine List.perm_of_nodup_nodup_toFinset_eq ?nd (nodup_toList _) ?eq
  case eq =>
    ext d; simp only [List.mem_toFinset,mem_toList,mem_univ,List.mem_flatMap]
    exact iff_true_intro ⟨f d,trivial,(h _).2 d |>.mpr rfl⟩
  case nd =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (h i).1,?_⟩
    exact (nodup_toList (univ : Finset I)).imp fun {i j} hij d hi hj =>
      hij (((h i).2 d |>.mp hi).symm.trans ((h j).2 d |>.mp hj))
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
lemma B_alt (G : Graph V E) (R : Rotation G) (x : Cyc G) : B G R x x=0 := by
  let L := fun a : E => ([(a,false),(a,true)] : List (Dart E))
  have hl (a : E) : (L a).Nodup ∧ ∀ d, d ∈ L a ↔ d.1=a := by
    refine ⟨by simp [L],?_⟩
    rintro ⟨b,t⟩; cases t <;> simp [L]
  have ht (a : E) : tot (ell G) (L a) = 0 := by
    ext y; simp [L,CharTwo.add_self_eq_zero]
  have he (a : E) : localQ (ell G) (L a) = outer (ec G a) (ec G a) := by
    ext y z; simp [L]
  have p := (flat_enum R.lists G.atv R.valid).trans (flat_enum L Prod.fst hl).symm
  have hh := diag_perm (ell G) x p
  rw [flat_local _ _ (local_total G R),flat_local _ _ ht] at hh
  simp_rw [he] at hh
  rw [←List.sum_toFinset _ (nodup_toList (univ : Finset V)),
    ←List.sum_toFinset _ (nodup_toList (univ : Finset E))] at hh
  simp only [toList_toFinset] at hh
  rw [B,LinearMap.add_apply,LinearMap.add_apply,hh,CharTwo.add_self_eq_zero]
end
end Interp
