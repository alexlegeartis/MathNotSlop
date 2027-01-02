import CompleteFaces
import Bridge
import Product
import Prism
import Boundary
import LowRanks
noncomputable section
open scoped BigOperators
namespace BL
variable {m : ℕ} (hm : 2≤m)
/-- The actual convex hull of the placed finite points has its vertices exactly
indexed by V m, is full-dimensional and centrally symmetric, and its actual
exposed edge pairs are precisely the explicit neighbor list. -/
theorem realization (poly : ClassicalPolyFacts) : ∃ t : ℝ, 0<t ∧
    Full (pos hm t) ∧ (∀ v, Exposed (pos hm t) ({v}:Set (V m))) ∧
    Function.Injective (pos hm t) ∧ (∀ v,pos hm t (inv v)= -pos hm t v) ∧
    ∀ v w, EEdge (pos hm t) v w ↔ adj (cycle hm) v w := by
  obtain ⟨t,ht,H⟩ := positive_shallow hm
  have F := full_pos hm t
  have E := global_singletons hm t ht H
  have P := poly (V m) (pos hm t) F E
  refine ⟨t,ht,F,E,exposed_inj E,pos_inv hm t,?_⟩
  intro v w
  exact (actual_edge_iff hm t ht H P v w).trans (adj_iff_listed hm v w).symm
/-- All exact strengthened labeling properties for the actual centrally symmetric
3-polytope, with rank m+1 and reversible positive weights. -/
theorem counterexample3 (poly : ClassicalPolyFacts) : ∃ t : ℝ, 0<t ∧
    Full (pos hm t) ∧ (∀ v,Exposed (pos hm t) ({v}:Set (V m))) ∧
    (∀ v,pos hm t (inv v) = -pos hm t v) ∧ (∀ v w,EEdge (pos hm t) v w↔adj (cycle hm) v w) ∧
    (∀ v, ((nb (cycle hm) v).map Prod.fst).Nodup) ∧
    (∀ v:V m, ∑ k : Option (Fin m),(unitLabel v k)^2=1) ∧
    (∀ v:V m,∀ k, unitLabel (inv v) k= -unitLabel v k) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (unitLabel : V m→Option (Fin m)→ℝ)))=m+1 ∧
    (∀ v:V m, 0<unitMass v) ∧
    (∀ v w : V m,∀ a, (w,a)∈nb (cycle hm) v → 0<unitWeight v w a ∧
      ∃ b,(v,b)∈nb (cycle hm) w ∧ unitMass v*unitWeight v w a=unitMass w*unitWeight w v b) ∧
    (∀ v:V m,∀ k, ((nb (cycle hm) v).map fun w => unitWeight v w.1 w.2*unitLabel w.1 k).sum=unitLabel v k) := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨t,ht,F,E,inj,I,A⟩ := realization hm poly
  refine ⟨t,ht,F,E,I,A,adj_nodup (cycle hm) (cycle_ne hm) (cycle_two_ne hm),unit_norm,unit_antipodal,?_ ,unit_mass_pos,?_ ,unit_label_eq (cycle hm)⟩
  · simpa using (rank_unit (K:=Fin m))
  · intro v w a h; obtain ⟨b,hb,hr⟩ := reverse_weight (cycle hm) v w a h
    exact ⟨unit_weight_pos (positive _ _ _ h),b,hb,unit_reversible hr⟩
/-- Higher-dimensional actual centered convex hull and exact graph of its
product with a cube; lifted equations, positivity and detailed balance. -/
theorem counterexample_high (poly : ClassicalPolyFacts) (prod : ClassicalProduct) (d : ℕ) (hd : 0<d) :
  ∃ t : ℝ, 0<t ∧ affineSpan ℝ (Set.range (prodPos (d:=d) (pos hm t)))=⊤ ∧
    Module.finrank ℝ (HSpace d)=3+d ∧
    (∀ z, GExposed (prodPos (d:=d) (pos hm t)) ({z}:Set (V m×(Fin d→Bool)))) ∧
    (∀ z, prodPos (pos hm t) (liftedInv (d:=d) z)= -prodPos (pos hm t) z) ∧
    (∀ z w : V m×(Fin d→Bool), GEdge (prodPos (pos hm t)) z w ↔
      (adj (cycle hm) z.1 w.1 ∧ z.2=w.2) ∨ (z.1=w.1 ∧ ∃ i,w.2=BLCube.flip z.2 i)) ∧
    (∀ z : V m×(Fin d→Bool),∑ k : Option (Fin m),(liftedLabel z k)^2=1) ∧
    (∀ z : V m×(Fin d→Bool),∀ k,liftedLabel (liftedInv z) k= -liftedLabel z k) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (liftedLabel : V m×(Fin d→Bool)→Option (Fin m)→ℝ)))=m+1 ∧
    (∀ v : V m,0<unitMass v) ∧ (∀ v w : V m,∀ a,(w,a)∈nb (cycle hm) v →
      0<unitWeight v w a/2 ∧ ∃ b,(v,b)∈nb (cycle hm) w ∧
        unitMass v*(unitWeight v w a/2)=unitMass w*(unitWeight w v b/2)) ∧
    0<(1:ℝ)/(2*(d:ℝ)) ∧
    (∀ v : V m,∀ u : Fin d→Bool,∀ k,
      ((nb (cycle hm) v).map fun w=>(unitWeight v w.1 w.2/2)*liftedLabel (w.1,u) k).sum +
      (∑ i : Fin d,(1/(2*(d:ℝ)))*liftedLabel (v,BLCube.flip u i) k)=liftedLabel (v,u) k) := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨t,ht,F,E,inj,I,A⟩ := realization hm poly
  obtain ⟨full,vertices,edges⟩ := prod (V m) (pos hm t) F E d
  refine ⟨t,ht,full,hdim d,vertices,lifted_pos_inv _ I,?_ ,lifted_norm,lifted_anti,?_ ,unit_mass_pos,?_ ,lifted_vertical_pos hd,lifted_eq hd (cycle hm)⟩
  · intro z w; rw [edges,A]
  · simpa using (lifted_rank (K:=Fin m) d)
  · intro v w a h; exact ⟨div_pos (unit_weight_pos (positive _ _ _ h)) (by norm_num),lifted_horizontal_rev (cycle hm) v w a h⟩
end BL
namespace Prism
lemma rank4 : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun z : Fin 12 × Bool => p z.1 z.2)))=4 := by
  rw [span,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
end Prism
namespace BLCube
lemma flip_ne {d : ℕ} (u : Fin d→Bool) (i : Fin d) : flip u i≠u := by
  intro h; have H := congrFun h i; cases e : u i <;> simp [flip,e] at H
lemma flip_unique {d : ℕ} (u : Fin d→Bool) : Function.Injective (flip u) := by
  intro i j h; by_contra hn
  have H := congrFun h i
  cases e : u i <;> simp [flip,hn,e] at H
end BLCube
#print axioms BL.label_eq
#print axioms BL.label_antipodal
#print axioms BL.reverse_weight
#print axioms BL.adj_nodup
#print axioms BL.unit_norm
#print axioms BL.rank_unit
#print axioms BL.unit_label_eq
#print axioms BL.unit_reversible
#print axioms BL.polygon_support
#print axioms BL.local_support
#print axioms BL.local_mate
#print axioms BL.pos_inv
#print axioms BL.level_outside_zero
#print axioms BL.positive_shallow
#print axioms BL.global_support
#print axioms BL.global_singletons
#print axioms BL.full_pos
#print axioms BL.cap_facet
#print axioms BL.lid_facet
#print axioms BL.listed_pair
#print axioms BL.listed_degree
#print axioms BL.complete_facet_list
#print axioms BL.actual_edge_iff
#print axioms BL.adj_iff_listed
#print axioms BL.realization
#print axioms BL.counterexample3
#print axioms BL.counterexample_high
#print axioms Prism.tables
#print axioms Prism.eqn
#print axioms Prism.anti
#print axioms Prism.norm2
#print axioms Prism.span
#print axioms Prism.rank4
#print axioms BLBoundary.endpoints
#print axioms BLBoundary.polygon
#print axioms BLBoundary.endpoint_rank
#print axioms BLBoundary.polygon_rank
#print axioms BLCube.flip_inv
#print axioms BLCube.flip_ne
#print axioms BLCube.flip_unique
