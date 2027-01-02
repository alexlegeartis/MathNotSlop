import Interpolation
import Extend
open Finset Set Function
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Edmonds' original, weaker definition requires only isometry equivariance. -/
def IsoCenter (C : (I→V)→V) : Prop :=
  ContinuousOn C (Domain I V) ∧
  (∀ v, AffineIndependent ℝ v → C v ∈ affineSpan ℝ (range v)) ∧
  (∀ v, AffineIndependent ℝ v → ∀ e : Equiv.Perm I,C (v∘e)=C v) ∧
  (∀ v, AffineIndependent ℝ v → ∀ f : V≃ᵃⁱ[ℝ] V,C (f∘v)=f (C v))
lemma center_iso {C : (I→V)→V} (h : Center C) : IsoCenter C := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro v hv f
  apply h.2.2.2 v hv f.toAffineMap
  exact ⟨1,by norm_num,fun x y=>by change dist (f x) (f y)=1*dist x y; rw [one_mul]; exact f.isometry.dist_eq x y⟩
lemma iso_fixed {C : (I→V)→V} (h : IsoCenter C) {v : I→V}
    (hv : AffineIndependent ℝ v) : C v ∈ affineSpan ℝ (range v) ∧ Fixed v (C v) := by
  refine ⟨h.2.1 v hv,?_⟩
  intro f hf
  obtain ⟨e,he⟩ := hf
  have H : (f∘v)=v∘e := funext he
  rw [←h.2.2.2 v hv f,H,h.2.2.1 v hv e]
lemma fixed_weights {v : I→V} (hv : AffineIndependent ℝ v) {w : I→ℝ} (hw : ∑ i,w i=1)
    (hp : Fixed v (comb w v)) (e : Equiv.Perm I) (he : Auto v e) (i : I) :
    w i=w (e i) := by
  obtain ⟨f,hf⟩ := extendDistances v (v∘e) he
  have hfix := hp f ⟨e,hf⟩
  have hf' : (f.toAffineMap∘v)=v∘e := funext hf
  have H := comb_affine (v:=v) hw f.toAffineMap
  rw [hf'] at H
  change comb w (v∘e)=f (comb w v) at H
  rw [hfix] at H
  have E : comb (w∘e.symm) v=comb w (v∘e) := by
    unfold comb
    exact Fintype.sum_equiv e.symm _ _ fun j=>by simp
  have hsum : ∑ j,(w∘e.symm) j=1 := (Fintype.sum_equiv e.symm _ _ fun j=>rfl).trans hw
  have hh := comb_inj hv hsum hw (E.trans H)
  simpa only [comp_apply,Equiv.symm_apply_apply] using congrFun hh (e i)
theorem realize_fixed {v : I→V} (hv : AffineIndependent ℝ v) {p : V}
    (hs : p ∈ affineSpan ℝ (range v)) (hf : Fixed v p) :
    ∃ C : (I→V)→V, Center C ∧ C v=p := by
  obtain ⟨w,hw,hp⟩ := span_comb hs
  rw [←hp] at hf
  have H (i j : I) (h : tag v i=tag v j) : w i=w j := by
    obtain ⟨e,he,ha⟩ := (tag_equiv hv i j).mp h
    simpa only [he] using fixed_weights hv hw hf e ha i
  obtain ⟨q,hq,hvals⟩ := tag_interpolate v w H
  exact ⟨qCenter q,q_center hq,(qCenter_at hw hvals).trans hp⟩
theorem center_values {v : I→V} (hv : AffineIndependent ℝ v) {p : V} :
    (∃ C : (I→V)→V,IsoCenter C ∧ C v=p) ↔
      p∈affineSpan ℝ (range v) ∧ Fixed v p := by
  constructor
  · rintro ⟨C,hC,rfl⟩
    exact iso_fixed hC hv
  · rintro ⟨hs,hf⟩
    obtain ⟨C,hC,hp⟩ := realize_fixed hv hs hf
    exact ⟨C,center_iso hC,hp⟩
lemma transitive_fixed {v : I→V} (hv : AffineIndependent ℝ v) (ht : Transitive v)
    {p : V} (hs : p∈affineSpan ℝ (range v)) (hf : Fixed v p) : p=bary v := by
  obtain ⟨w,hw,hp⟩ := span_comb hs
  rw [←hp] at hf
  have h (i j : I) : w i=w j := by
    obtain ⟨e,he,hE⟩ := ht i j
    simpa only [he] using fixed_weights hv hw hf e hE i
  have E : w=gw I := by
    funext i
    have H : (Fintype.card I:ℝ)*w i=1 := by
      calc
        _ = ∑ j:I,w i := by simp
        _ = ∑ j:I,w j := sum_congr rfl fun j _=>h i j
        _ = _ := hw
    unfold gw
    rw [←one_div]
    apply (eq_div_iff (card_pos_real (I:=I)).ne').mpr
    simpa only [mul_comm] using H
  rw [←hp,E]
  rfl
theorem unique_transitive {v : I→V} (hv : AffineIndependent ℝ v) :
    (∀ C : (I→V)→V,IsoCenter C → C v=bary v) ↔ Transitive v := by
  constructor
  · intro h
    apply (finite_family_transitive hv).mp
    intro a
    exact h _ (center_iso (family_center a))
  · intro h C hC
    obtain ⟨hs,hf⟩ := iso_fixed hC hv
    exact transitive_fixed hv h hs hf
end
end Edmonds
