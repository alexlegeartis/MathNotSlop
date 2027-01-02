import PolyBasics
import Rank
import Cube
import Edges
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
noncomputable section
open scoped BigOperators
namespace BL
variable {X V : Type*} [AddCommGroup X] [Module ℝ X]
def GAff (f : X→ℝ) : Prop := ∀ p q : X, ∀ a b : ℝ, a+b=1 → f (a • p+b • q)=a*f p+b*f q
def GExposed (p : V→X) (S : Set V) : Prop := ∃ f : X→ℝ, GAff f ∧ ∀ v, f (p v)≤0 ∧ (f (p v)=0 ↔ v∈S)
def GEdge (p : V→X) (v w : V) : Prop := v≠w ∧ GExposed p ({v,w}:Set V)
abbrev HSpace (d : ℕ) := Space × (Fin d→ℝ)
def prodPos (p : V→Space) {d : ℕ} (z : V×(Fin d→Bool)) : HSpace d := (p z.1,fun i=>sign (z.2 i))
/-- Prior: exact Cartesian product of polytopes, dimension and vertex/edge faces.
The cube graph joins exactly pairs differing by one sign. Ziegler Example 2.7;
Matousek §5.3 cube face characterization. No assumption specific to our caps. -/
def ClassicalProduct : Prop := ∀ (V : Type) [Fintype V] (p : V→Space), Full p →
  (∀ v, Exposed p ({v}:Set V)) → ∀ d : ℕ,
  affineSpan ℝ (Set.range (prodPos (d:=d) p))=⊤ ∧
  (∀ z, GExposed (prodPos (d:=d) p) ({z}:Set (V×(Fin d→Bool)))) ∧
  ∀ z w : V×(Fin d→Bool), GEdge (prodPos (d:=d) p) z w ↔
    (EEdge p z.1 w.1 ∧ z.2=w.2) ∨ (z.1=w.1 ∧ ∃ i, w.2=BLCube.flip z.2 i)
lemma hdim (d : ℕ) : Module.finrank ℝ (HSpace d)=3+d := by
  simp [HSpace,Space,P2,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
variable {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
def liftedLabel {d : ℕ} (z : Vertex K×(Fin d→Bool)) : Option K→ℝ := unitLabel z.1
def liftedInv {d : ℕ} (z : Vertex K×(Fin d→Bool)) : Vertex K×(Fin d→Bool) := (inv z.1,fun i=> !(z.2 i))
lemma lifted_pos_inv {d : ℕ} (p : Vertex K→Space) (h : ∀ v,p (inv v)= -p v) (z : Vertex K×(Fin d→Bool)) :
    prodPos p (liftedInv z)= -prodPos p z := by
  ext <;> simp [prodPos,liftedInv,h,sign_neg]
lemma lifted_anti {d : ℕ} (z : Vertex K×(Fin d→Bool)) (k : Option K) :
    liftedLabel (liftedInv z) k= -liftedLabel z k := unit_antipodal z.1 k
lemma lifted_norm {d : ℕ} (z : Vertex K×(Fin d→Bool)) : ∑ k : Option K,(liftedLabel z k)^2=1 := unit_norm z.1
lemma lifted_rank (d : ℕ) : Module.finrank ℝ (Submodule.span ℝ (Set.range (liftedLabel (K:=K) (d:=d))))=Fintype.card K+1 := by
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (BLCube.lift (d:=d) (unitLabel : Vertex K→Option K→ℝ))))=_
  rw [BLCube.lift_range, rank_unit]
lemma lifted_eq {d : ℕ} (hd : 0<d) (σ : Equiv.Perm (Cap K)) (v : Vertex K) (u : Fin d→Bool) (k : Option K) :
    ((nb σ v).map fun w => (unitWeight v w.1 w.2/2)*liftedLabel (w.1,u) k).sum +
      (∑ i : Fin d, (1/(2*(d:ℝ)))*liftedLabel (v,BLCube.flip u i) k)=liftedLabel (v,u) k := by
  let L : List (Vertex K×ℝ) := (nb σ v).map fun w=>(w.1,unitWeight v w.1 w.2)
  have he : (L.map fun w=>w.2*unitLabel w.1 k).sum=unitLabel v k := by simpa [L,List.map_map,Function.comp_def] using unit_label_eq σ v k
  simpa [liftedLabel,L,BLCube.lift,List.map_map,Function.comp_def] using BLCube.equation_list hd (fun v=> unitLabel v k) v u L he
lemma lifted_horizontal_rev (σ : Equiv.Perm (Cap K)) (v w : Vertex K) (a : ℝ) (h : (w,a)∈nb σ v) :
    ∃ b, (v,b)∈nb σ w ∧ unitMass v*(unitWeight v w a/2)=unitMass w*(unitWeight w v b/2) := by
  obtain ⟨b,hb,hh⟩ := reverse_weight σ v w a h
  exact ⟨b,hb,BLCube.rev_horizontal _ _ _ _ (unit_reversible hh)⟩
lemma lifted_vertical_pos {d : ℕ} (hd : 0<d) : 0<(1:ℝ)/(2*(d:ℝ)) := by positivity
end BL
