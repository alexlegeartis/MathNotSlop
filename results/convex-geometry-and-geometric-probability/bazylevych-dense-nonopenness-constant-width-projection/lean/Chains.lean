import Plane
import Cover
import Mathlib.Topology.Order.IntermediateValue
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every antipodal diameter in a pinched body meets a finite vertex set. -/
def Pinched {d : ℝ} (A : WB E d) : Prop :=
  ∃ V : Finset E, ∀ u : E, ∀ hu : ‖u‖=1,
    plus A u hu ∈ V ∨ plus A (-u) (by simpa using hu) ∈ V

/-- Blaschke's classical density of planar Reuleaux polygons, whose
diameters all meet their finite set of vertices. Independent prior. -/
def ReuleauxPrior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ L : Submodule ℝ E, Module.finrank ℝ L=2 → ∀ d : ℝ, 0<d →
    ∀ A : WB L d, ∀ η>0, ∃ B : WB L d, Pinched B ∧ hausdorffDist B.K A.K<η

def Edge (D : Set E) (d : ℝ) (x y : E) : Prop :=
  x∈D ∧ y∈D ∧ dist x y=d

lemma edge_symm {D : Set E} {d : ℝ} {x y : E} (h : Edge D d x y) : Edge D d y x :=
  ⟨h.2.1,h.1,by rw [dist_comm]; exact h.2.2⟩

lemma closed_max {d : ℝ} (A : WB E d) (f : ℝ→E) (hf : Continuous f) (q : E) :
    IsClosed {t : ℝ | Maximizes A.K (f t) q} := by
  by_cases hq : q∈A.K
  · have he : {t : ℝ | Maximizes A.K (f t) q} = ⋂ z : A.K, {t : ℝ | ⟪(z:E),f t⟫_ℝ≤⟪q,f t⟫_ℝ} := by
      ext t
      simp only [mem_setOf_eq,Maximizes,hq,true_and,mem_iInter,Subtype.forall]
    rw [he]
    exact isClosed_iInter (fun z => isClosed_le (continuous_const.inner hf) (continuous_const.inner hf))
  · have he : {t : ℝ | Maximizes A.K (f t) q} = ∅ := by ext t; simp [Maximizes,hq]
    rw [he]
    exact isClosed_empty

noncomputable def posPt {d : ℝ} (R : WB E d) (f : ℝ→E) (hunit : ∀ t,‖f t‖=1) (t : ℝ) : E :=
  plus R (f t) (hunit t)
noncomputable def negPt {d : ℝ} (R : WB E d) (f : ℝ→E) (hunit : ∀ t,‖f t‖=1) (t : ℝ) : E :=
  plus R (-f t) (by simpa using hunit t)

/-- All diameter endpoints across a parameter interval. It is harmless to use
the entire endpoint set rather than selecting its finite connected subchain. -/
noncomputable def endSet {d : ℝ} (R : WB E d) (f : ℝ→E) (hunit : ∀ t,‖f t‖=1)
    (a b : ℝ) : Set E :=
  posPt R f hunit '' Icc a b ∪ negPt R f hunit '' Icc a b

lemma endSet_subset {d : ℝ} (hd : 0<d) (R : WB E d) (f : ℝ→E)
    (hunit : ∀ t,‖f t‖=1) (a b : ℝ) :
    endSet R f hunit a b ⊆ R.K := by
  rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact (plus_max hd R (f t) (hunit t)).1
  · exact (plus_max hd R (-f t) (by simpa using hunit t)).1

lemma antipodal_edge {d : ℝ} (hd : 0<d) (R : WB E d) (f : ℝ→E)
    (hunit : ∀ t,‖f t‖=1) {a b t : ℝ} (ht : t∈Icc a b) :
    Edge (endSet R f hunit a b) d (posPt R f hunit t) (negPt R f hunit t) := by
  refine ⟨Or.inl (mem_image_of_mem _ ht), Or.inr (mem_image_of_mem _ ht),?_⟩
  rw [dist_eq_norm,posPt,negPt,antipode hd R (f t) (hunit t),
    norm_smul,Real.norm_eq_abs,abs_of_pos hd,hunit t,mul_one]

/-- Finite pinching yields connected diameter paths along a continuous normal
arc. The finite closed cover argument replaces explicit endpoint sorting. -/
theorem pinch_chain {d : ℝ} (hd : 0<d) (R : WB E d) (hp : Pinched R)
    (f : ℝ→E) (hf : Continuous f) (hunit : ∀ t,‖f t‖=1)
    {a b : ℝ} (hab : a≤b) :
    Relation.ReflTransGen (Edge (endSet R f hunit a b) d)
      (posPt R f hunit a) (posPt R f hunit b) := by
  classical
  obtain ⟨V,hV⟩ := hp
  let U : (V × Bool)→Set ℝ := fun i =>
    {t | Maximizes R.K (if i.2 then f t else -f t) i.1.val}
  have hclosed (i : V × Bool) : IsClosed (U i) := by
    rcases i with ⟨q,flag⟩
    cases flag
    · exact closed_max R (fun t=>-f t) hf.neg q.val
    · exact closed_max R f hf q.val
  have hcov : ∀ t∈Icc a b, ∃ i : V × Bool,t∈U i := by
    intro t ht
    rcases hV (f t) (hunit t) with h|h
    · exact ⟨(⟨_,h⟩,true),plus_max hd R (f t) (hunit t)⟩
    · exact ⟨(⟨_,h⟩,false),plus_max hd R (-f t) (by simpa using hunit t)⟩
  have hpath := cover_path (s:=Icc a b) isPreconnected_Icc U hclosed hcov
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  apply hpath.lift' (posPt R f hunit)
  intro x y hstep
  obtain ⟨hx,hy,⟨q,flag⟩,hxq,hyq⟩ := hstep
  cases flag
  · have hq1 := max_unique hd R (-f x) (by simpa using hunit x) hxq
    have hq2 := max_unique hd R (-f y) (by simpa using hunit y) hyq
    have he : negPt R f hunit x = negPt R f hunit y := hq1.symm.trans hq2
    have h1 := antipodal_edge hd R f hunit hx
    have h2 := edge_symm (antipodal_edge hd R f hunit hy)
    have hh := Relation.ReflTransGen.single h1
    rw [he] at hh
    exact hh.tail h2
  · have hq1 := max_unique hd R (f x) (hunit x) hxq
    have hq2 := max_unique hd R (f y) (hunit y) hyq
    have he : posPt R f hunit x = posPt R f hunit y := hq1.symm.trans hq2
    change Relation.ReflTransGen _ (posPt R f hunit x) (posPt R f hunit y)
    rw [←he]

end Baz
