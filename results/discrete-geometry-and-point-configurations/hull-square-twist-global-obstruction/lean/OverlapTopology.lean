import Perimeter

namespace SquareTwist

open Set Metric
open scoped Topology

noncomputable def Affine.inv (f : Affine) : Affine :=
  ⟨f.yy/f.det,-f.xy/f.det,-f.yx/f.det,f.xx/f.det,
    (f.xy*f.ty-f.yy*f.tx)/f.det,(f.yx*f.tx-f.xx*f.ty)/f.det⟩

lemma Affine.eval_inv_eval (f : Affine) (h : f.det≠0) (p : P) : f.inv.eval (f.eval p)=p := by
  apply Prod.ext <;> simp [Affine.inv,Affine.eval] <;> field_simp [h] <;> unfold Affine.det <;> ring
lemma Affine.eval_eval_inv (f : Affine) (h : f.det≠0) (p : P) : f.eval (f.inv.eval p)=p := by
  apply Prod.ext <;> simp [Affine.inv,Affine.eval] <;> field_simp [h] <;> unfold Affine.det <;> ring
lemma Affine.eval_continuous (f : Affine) : Continuous f.eval := by
  unfold Affine.eval
  exact (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const).prodMk
    (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const)

/-- The images used in every comparison are topologically open polygon interiors. -/
lemma image_open_isOpen (F : Face→Affine) (hF : ∀ u,Rigid (F u)) (u : Face) : IsOpen {p : P | ImageOpen F u p} := by
  have he : {p : P | ImageOpen F u p} = (F u).inv.eval ⁻¹' {x : P | openQ (faceQuad u) x} := by
    ext p; constructor
    · rintro ⟨x,hx,rfl⟩
      change openQ (faceQuad u) ((F u).inv.eval ((F u).eval x))
      rwa [Affine.eval_inv_eval _ (hF u).det_ne_zero]
    · intro hp
      exact ⟨(F u).inv.eval p,hp,Affine.eval_eval_inv _ (hF u).det_ne_zero p⟩
  rw [he]; exact (openQ_isOpen _).preimage (Affine.eval_continuous _)

/-- A common interior point is an actual positive-radius ball of overlap. -/
theorem overlap_contains_ball (F : Face→Affine) (hF : ∀ u,Rigid (F u)) {u v : Face} (h : Overlap F u v) :
    ∃ p : P, ∃ ε : ℝ, 0<ε ∧ ball p ε ⊆ {x : P | ImageOpen F u x ∧ ImageOpen F v x} := by
  obtain ⟨p,hu,hv⟩ := h
  have hopen := (image_open_isOpen F hF u).inter (image_open_isOpen F hF v)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hopen p ⟨hu,hv⟩
  exact ⟨p,ε,hε,hb⟩

/-- A strict crease/face incidence is precisely the source's positive-length
crease/face overlap case: it contains an interval of crease parameters. -/
theorem strict_incidence_interval (F : Face→Affine) (hF : ∀ u,Rigid (F u)) {e : CreaseID} {u k : Face}
    (h : CreaseMeetsOpen F e u k) :
    ∃ s t : ℝ, 0<s ∧ s<t ∧ t<1 ∧ ∀ z ∈ Icc s t,
      ImageOpen F k ((F u).eval (mix (rp (crease e).full.edge.a) (rp (crease e).full.edge.b) z)) := by
  obtain ⟨p,⟨x,⟨a,ha,ha1,rfl⟩,rfl⟩,hk⟩ := h
  let g : ℝ→P := fun z=>(F u).eval (mix (rp (crease e).full.edge.a) (rp (crease e).full.edge.b) z)
  have hg : Continuous g := (Affine.eval_continuous _).comp (mix_continuous _ _)
  have ho : IsOpen (g ⁻¹' {p : P | ImageOpen F k p}) := (image_open_isOpen F hF k).preimage hg
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho a hk
  let δ := min (ε/2) ((1-a)/2)
  have hδ : 0<δ := lt_min (by positivity) (by linarith)
  have hδe : δ<ε := (min_le_left _ _).trans_lt (by linarith)
  have hδa : δ<1-a := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨a,a+δ,ha,by linarith,by linarith,?_⟩
  intro z hz
  have hdist : dist z a<ε := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
  exact he hdist

end SquareTwist
