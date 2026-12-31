import OrientedBoundary
import Attainment
import InjectiveMix
import StarConclusions
namespace BBN
open Set Finset
open scoped BigOperators

noncomputable def L2IV {Y : Type*} [MetricSpace Y] (d : Nat) (s : Fin (d+1)→Y) : ℝ :=
    L2AV d (fun i=> (⟨s i,⟨i,rfl⟩⟩ : Set.range s))

theorem L2IV_eq {Y : Type*} [MetricSpace Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    L2IV d s=IV d s := (IV_eq_L2_range hd s).symm

theorem source_intrinsic_weak_failure (d : Nat) (hd : 2≤d) :
    (∑ i : Fin (d+1), L2IV d (replacement d i))<L2IV d (leaf d) := by
  simp_rw [L2IV_eq d (show 0<d by omega)]
  exact star_weak_failure d hd

theorem source_ambient_injective_isStrong {Y : Type*} [MetricSpace Y] [Fintype Y]
    (d : Nat) (hd : 0<d) : IsStrongOriented d (injectiveL2AV (Y:=Y) d) := by
  have H : injectiveL2AV (Y:=Y) d=L2AV (Y:=Y) d :=
    funext (injectiveL2AV_eq_L2AV d hd)
  rw [H]
  exact source_ambient_isStrong d hd

theorem source_arity_two {Y : Type*} [MetricSpace Y] (s : Fin 2→Y) :
    L2AV 1 s=dist (s 0) (s 1) ∧ L2IV 1 s=dist (s 0) (s 1) := by
  rw [L2AV_eq 1 (by decide),L2IV_eq 1 (by decide),AV_arity_two,IV_arity_two]
  exact ⟨rfl,rfl⟩

theorem source_extension_comparison {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [Fintype Y]
    (G : GrunbaumPrior) (d : Nat) (hd : 0<d) (e : Y→Z)
    (he : ∀ x y, dist (e x) (e y)=dist x y) (z : Z)
    (hz : z∉Set.range e) (hcover : ∀ x : Z, x=z ∨ x∈Set.range e)
    (s : Fin (d+1)→Y) :
    L2AV d (e ∘ s)≤L2AV d s ∧ L2AV d s≤L d^d*L2AV d (e ∘ s) := by
  simp only [L2AV_eq d hd]
  exact one_point_comparison G d hd e he z hz hcover s

theorem source_sharp_extension (d : Nat) (hd : 0<d) (C : ℝ) (hC : C<L d^d) :
    C*L2AV d (leaf d)<L2AV d (leafRangeTuple d) := by
  simp only [L2AV_eq d hd]
  exact star_constant_sharp d hd C hC

#print axioms source_intrinsic_weak_failure
#print axioms source_ambient_isStrong
#print axioms source_ambient_injective_isStrong
#print axioms source_arity_two
#print axioms source_extension_comparison
#print axioms source_sharp_extension
end BBN
