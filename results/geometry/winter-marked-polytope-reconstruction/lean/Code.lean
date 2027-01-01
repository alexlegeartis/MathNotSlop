import Planar
import Mathlib.Data.Fintype.Pi
open scoped BigOperators Polynomial
namespace Winter
open Polynomial
noncomputable section

def PolyDist {m : ℕ} (e : Equiv.Perm (Fin m)) (A L : Fin m → ℝ) :
    Set (Fin m → Fin m → ℝ) :=
  {D | ∃ (x : Fin m → P2) (h : ℝ), Function.Injective x ∧
    (∀ i, sq2 (x i)+h^2 = A i) ∧ (∀ i, dist2 (x i) (x (e i)) = L i) ∧
    0 < ∑ i, det2 (x i) (x (e i)) ∧ D=fun i j => dist2 (x i) (x j)}

theorem finite_square_roots (c : ℝ) : Set.Finite {y : ℝ | y^2=c} := by
  let p : ℝ[X] := X^2-C c
  have hp := monic_X_pow_sub_C c (n:=2) (by decide)
  have hfin : Set.Finite {x : ℝ | p.IsRoot x} :=
    Polynomial.finite_setOfPred_isRoot hp.ne_zero
  apply hfin.subset
  intro y hy
  change y^2=c at hy
  simp [p, Polynomial.IsRoot,hy]

theorem finite_polygon_dist (sab : SabitovInput) {m : ℕ}
    (hm : 2 ≤ m) (A L : Fin m → ℝ) :
    (PolyDist (finRotate m) A L).Finite := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  let e := finRotate (n+2)
  have he (i : Fin (n+2)) : e i ≠ i := by
    intro hh
    have := congrArg Fin.val hh
    change (finRotate _ i).val = i.val at this
    rw [coe_finRotate] at this
    split at this
    · rename_i h
      rw [h] at this
      simp at this
    · omega
  let S := PolyDist e A L
  let B (t : ℝ) : Set (Fin (n+2) → ℝ) :=
    {g | ∀ i, g i ^ 2 = L i * (A i-t) -
      ((A i-A (e i)+L i)/2)^2}
  have hB (t : ℝ) : (B t).Finite := by
    exact Set.Finite.pi' (fun i => finite_square_roots _)
  let C := ⋃ t ∈ Heights e A L, Prod.mk t '' B t
  have hC : C.Finite := (finite_heights sab e he A L).biUnion
    (fun t _ => (hB t).image _)
  let x (D : S) := Classical.choose D.2
  let h (D : S) := Classical.choose (Classical.choose_spec D.2)
  have hx (D : S) : Function.Injective (x D) ∧
      (∀ i, sq2 (x D i)+h D^2 = A i) ∧
      (∀ i, dist2 (x D i) (x D (e i)) = L i) ∧
      0 < ∑ i, det2 (x D i) (x D (e i)) ∧
      D.1 = fun i j => dist2 (x D i) (x D j) :=
    Classical.choose_spec (Classical.choose_spec D.2)
  let code (D : S) := (h D^2,fun i => det2 (x D i) (x D (e i)))
  have hcode (D : S) : code D ∈ C := by
    obtain ⟨hi,hr,hl,ha,hD⟩ := hx D
    apply Set.mem_biUnion (s:=Heights e A L) (t:=fun t => Prod.mk t '' B t)
      (x:=h D^2)
    · exact ⟨x D,h D,rfl,hr,hl,ha⟩
    · refine ⟨fun i => det2 (x D i) (x D (e i)), ?_,rfl⟩
      intro i
      exact det_sq_formula _ _ _ _ _ _ (hr i) (hr (e i)) (hl i)
  let F : S → C := fun D => ⟨code D,hcode D⟩
  have hinj : Function.Injective F := by
    intro D E hh
    have hc : code D = code E := congrArg Subtype.val hh
    have ht := congrArg Prod.fst hc
    have hd := congrArg Prod.snd hc
    obtain ⟨hi,hr,hl,ha,hD⟩ := hx D
    obtain ⟨hj,hs,hk,hb,hE⟩ := hx E
    apply Subtype.ext
    rw [hD,hE]
    funext i j
    apply cyclic_code_determines (x D) (x E) hi
    · intro k
      have hh := hr k
      have hh' := hs k
      change h D^2 = h E^2 at ht
      linarith
    · intro k
      exact (hl k).trans (hk k).symm
    · intro k
      exact congrFun hd k
  let : Finite C := hC
  exact @Set.toFinite _ S (Finite.of_injective F hinj)
end
end Winter
