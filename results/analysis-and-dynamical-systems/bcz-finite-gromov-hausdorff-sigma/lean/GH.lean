import Correspondence
noncomputable section
open Finset Set Function Filter
open scoped Topology
namespace BCZ

-- Minimum over the actual finite set of two-sided correspondences.
def rawGH (X Y:Code) : ℝ :=
  (Finset.univ : Finset (Corr (Fin X.n) (Fin Y.n))).inf' Finset.univ_nonempty
    (fun R=>R.distortion X.D Y.D/2)

theorem rawGH_le {X Y:Code} (R:Corr (Fin X.n) (Fin Y.n)) :
    rawGH X Y≤R.distortion X.D Y.D/2 := by
  unfold rawGH
  exact Finset.inf'_le (fun R=>R.distortion X.D Y.D/2) (mem_univ R)

theorem rawGH_minimum (X Y:Code) :
    ∃ R:Corr (Fin X.n) (Fin Y.n),rawGH X Y=R.distortion X.D Y.D/2 := by
  obtain ⟨R,hR,he⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset (Corr (Fin X.n) (Fin Y.n))).Nonempty)
    (fun R=>R.distortion X.D Y.D/2)
  exact ⟨R,he⟩

theorem rawGH_nonneg (X Y:Code) : 0≤rawGH X Y := by
  obtain ⟨R,hr⟩ := rawGH_minimum X Y
  rw [hr]; exact div_nonneg (R.dis_nonneg X.D Y.D) (by norm_num)

theorem rawGH_self (X:Code) : rawGH X X=0 := by
  apply le_antisymm _ (rawGH_nonneg _ _)
  have H := Corr.dis_graph_le X.D X.D id surjective_id 0 (fun a a'=>by simp)
  have h := rawGH_le (X:=X) (Y:=X) (Corr.graph id surjective_id)
  linarith

theorem rawGH_comm (X Y:Code) : rawGH X Y=rawGH Y X := by
  suffices H : ∀ X Y:Code,rawGH X Y≤rawGH Y X from le_antisymm (H X Y) (H Y X)
  intro X Y
  obtain ⟨R,hr⟩ := rawGH_minimum Y X
  have H := rawGH_le (X:=X) (Y:=Y) R.flip
  rwa [Corr.dis_flip,← hr] at H

theorem rawGH_triangle (X Y Z:Code) : rawGH X Z≤rawGH X Y+rawGH Y Z := by
  obtain ⟨R,hr⟩ := rawGH_minimum X Y
  obtain ⟨S,hs⟩ := rawGH_minimum Y Z
  have H := Corr.dis_comp X.D Y.D Z.D R S
  have H' := rawGH_le (X:=X) (Y:=Z) (R.comp S)
  linarith

instance : PseudoMetricSpace Code where
  dist := rawGH
  dist_self := rawGH_self
  dist_comm := rawGH_comm
  dist_triangle := rawGH_triangle

def GH := SeparationQuotient Code
instance : MetricSpace GH := inferInstanceAs (MetricSpace (SeparationQuotient Code))
def mkGH (X:Code) : GH := SeparationQuotient.mk X

theorem mkGH_dist (X Y:Code) : dist (mkGH X) (mkGH Y)=rawGH X Y :=
  SeparationQuotient.dist_mk X Y

theorem mkGH_surj : Surjective mkGH := SeparationQuotient.surjective_mk

theorem mkGH_eq_iff (X Y:Code) :
    mkGH X=mkGH Y↔∃ R:Corr (Fin X.n) (Fin Y.n),R.distortion X.D Y.D=0 := by
  rw [← dist_eq_zero,mkGH_dist]
  constructor
  · intro h
    obtain ⟨R,he⟩ := rawGH_minimum X Y
    exact ⟨R,by linarith⟩
  · rintro ⟨R,h⟩
    exact le_antisymm (by linarith [rawGH_le (X:=X) (Y:=Y) R]) (rawGH_nonneg X Y)

theorem mkGH_near_iff (X Y:Code) (ε:ℝ) :
    dist (mkGH X) (mkGH Y)≤ε ↔
      ∃ R:Corr (Fin X.n) (Fin Y.n),R.distortion X.D Y.D≤2*ε := by
  rw [mkGH_dist]
  constructor
  · intro h; obtain ⟨R,he⟩ := rawGH_minimum X Y; exact ⟨R,by linarith⟩
  · rintro ⟨R,h⟩; linarith [rawGH_le (X:=X) (Y:=Y) R]

theorem mkGH_near_lt_iff (X Y:Code) (ε:ℝ) :
    dist (mkGH X) (mkGH Y)<ε ↔
      ∃ R:Corr (Fin X.n) (Fin Y.n),R.distortion X.D Y.D<2*ε := by
  rw [mkGH_dist]
  constructor
  · intro h; obtain ⟨R,he⟩ := rawGH_minimum X Y; exact ⟨R,by linarith⟩
  · rintro ⟨R,h⟩; linarith [rawGH_le (X:=X) (Y:=Y) R]

theorem mkGH_equiv_iff (X Y:Code) (hX:X.D.Separating) (hY:Y.D.Separating) :
    mkGH X=mkGH Y↔∃ e:Fin X.n≃Fin Y.n,∀ a a',Y.D.d (e a) (e a')=X.D.d a a' := by
  rw [mkGH_eq_iff]
  constructor
  · rintro ⟨R,h⟩; exact Corr.zero_isometry hX hY R h
  · rintro ⟨e,he⟩
    refine ⟨Corr.graph e e.surjective,?_⟩
    apply le_antisymm _ (Corr.dis_nonneg X.D Y.D _)
    apply Corr.dis_graph_le X.D Y.D e e.surjective
    intro a a'; rw [he,sub_self,abs_zero]

-- Every array represents a genuine finite metric space via its
-- zero-distance quotient. This justifies using pseudometrics at
-- deformation endpoints, rather than altering the space in the question.
theorem separating_rep (X:Code) : ∃ Y:Code,Y.D.Separating∧mkGH X=mkGH Y := by
  let pm := X.D.toPseudoMetricSpace
  let α := @SeparationQuotient (Fin X.n) pm.toUniformSpace.toTopologicalSpace
  letI : MetricSpace α := @SeparationQuotient.instMetricSpace (Fin X.n) pm
  let q : Fin X.n→α := @SeparationQuotient.mk (Fin X.n) pm.toUniformSpace.toTopologicalSpace
  have hq : Surjective q := @SeparationQuotient.surjective_mk (Fin X.n) pm.toUniformSpace.toTopologicalSpace
  letI : Nonempty α := ⟨q (⟨0,X.hn⟩ : Fin X.n)⟩
  letI : Finite α := Finite.of_surjective q hq
  letI : Fintype α := Fintype.ofFinite _
  let Y := Code.ofFinite (PD.fromPseudoMetric α)
  let f : Fin X.n→Fin Y.n := fun x=>Code.equivOfFinite (PD.fromPseudoMetric α) (q x)
  have hf : Surjective f := (Code.equivOfFinite (PD.fromPseudoMetric α)).surjective.comp hq
  have hsep : Y.D.Separating := by
    intro a b hab
    change dist ((Fintype.equivFin α).symm a) ((Fintype.equivFin α).symm b)=0 at hab
    exact (Fintype.equivFin α).symm.injective (eq_of_dist_eq_zero hab)
  refine ⟨Y,hsep, (mkGH_eq_iff X Y).mpr ⟨Corr.graph f hf,?_⟩⟩
  apply le_antisymm _ (Corr.dis_nonneg X.D Y.D _)
  apply Corr.dis_graph_le X.D Y.D f hf
  intro a a'
  unfold f Y
  rw [Code.ofFinite_d]
  have hdist : dist (q a) (q a')=X.D.d a a' := @SeparationQuotient.dist_mk (Fin X.n) pm a a'
  change |X.D.d a a'-dist (q a) (q a')|≤0
  rw [hdist,sub_self,abs_zero]

def Rep (x:GH) : Code := Classical.choose (separating_rep (Classical.choose (mkGH_surj x)))

theorem Rep_sep (x:GH) : (Rep x).D.Separating :=
  (Classical.choose_spec (separating_rep (Classical.choose (mkGH_surj x)))).1

theorem mkGH_Rep (x:GH) : mkGH (Rep x)=x :=
  (Classical.choose_spec (separating_rep (Classical.choose (mkGH_surj x)))).2.symm.trans (Classical.choose_spec (mkGH_surj x))

end BCZ
