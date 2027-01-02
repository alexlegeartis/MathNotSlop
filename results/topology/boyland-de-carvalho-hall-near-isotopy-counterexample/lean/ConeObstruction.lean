import Cone
import Helpers
namespace NearIso
open Set Filter Topology
def LocalReal (q : Z) : Prop :=
  ∃ U : Set Z, IsOpen U ∧ q ∈ U ∧ ∃ φ : Z → ℝ, ContinuousOn φ U ∧ InjOn φ U
noncomputable def half : I := ⟨1/2,by norm_num⟩
noncomputable def test : Z := pack (z 0) half
lemma test_local : LocalReal test := by
  let U := {q : Z | 0 < q.val.2 ∧ lab q = z 0}
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have H := (continuous_snd.comp continuous_subtype_val).continuousAt.eventually (lt_mem_nhds hq.1)
    have E := (lab_contAt q hq.1).eventually ((z_iso 0).mem_nhds (show lab q ∈ ({z 0}:Set X) from hq.2))
    exact inter_mem H E
  refine ⟨U,ho,⟨by change 0 < (1/2:ℝ); norm_num,lab_pack _ _ (by norm_num [half])⟩,fun q=>q.val.2,
    (continuous_snd.comp continuous_subtype_val).continuousOn,?_⟩
  intro q hq q' hq' e
  calc
    q = pack (lab q) (ht q) := (pack_lab q).symm
    _ = pack (lab q') (ht q') := by rw [hq.2,hq'.2,show ht q=ht q' from Subtype.ext e]
    _ = q' := pack_lab q'
lemma local_transport (g : Z ≃ₜ Z) (q : Z) (hq : LocalReal q) : LocalReal (g q) := by
  obtain ⟨U,ho,hq,φ,hc,hi⟩ := hq
  have E : MapsTo g.symm (g '' U) U := by
    rintro y ⟨x,hx,rfl⟩; simpa
  refine ⟨g '' U,g.isOpenMap _ ho,mem_image_of_mem _ hq,φ ∘ g.symm,hc.comp g.symm.continuous.continuousOn E,?_⟩
  intro x hx y hy hxy
  exact g.symm.injective (hi (E hx) (E hy) hxy)
lemma base_no_local (t s : I) : ¬LocalReal (pack (base t) s) := by
  rintro ⟨U,ho,hq,φ,hc,hi⟩
  let F : I × I → Z := fun p => pack (base p.1) p.2
  have cF : Continuous F := pack_cont.comp ((base_cont.comp continuous_fst).prodMk continuous_snd)
  let V := F ⁻¹' U
  have cV : IsOpen V := ho.preimage cF
  have nV : V.Nonempty := ⟨(t,s),hq⟩
  apply ConeObstruction.no_rect V cV nV (φ ∘ F) (hc.comp cF.continuousOn (fun _ hx => hx))
  intro x hx y hy e
  have Eq := hi hx.1 hy.1 e
  obtain ⟨e1,e2⟩ := pack_eq hx.2 Eq
  exact Prod.ext (Subtype.ext (congrArg (fun p : X => p.val.1) e1)) e2
lemma local_positive (q : Z) (hq : LocalReal q) : 0 < q.val.2 ∧ 0 < (lab q).val.2 := by
  have hs : 0 < q.val.2 := by
    by_contra! h
    have E : ht q=t0 := Subtype.ext (le_antisymm h (height_bounds q).1)
    have H : q = pack (base t0) t0 := by
      conv_lhs => rw [← pack_lab q,E,pack_zero]
      rfl
    rw [H] at hq
    exact base_no_local _ _ hq
  refine ⟨hs,?_⟩
  by_contra! h
  have E : (lab q).val.2=0 := le_antisymm h (bounds (lab q).property).2.1
  let t : I := ⟨(lab q).val.1,(bounds (lab q).property).1⟩
  have e : lab q=base t := Subtype.ext (Prod.ext rfl E)
  have H := pack_lab q
  rw [e] at H
  exact base_no_local t (ht q) (by rwa [H])
lemma labels_constant (g : I → Z ≃ₜ Z) (hg : ContinuousHomeoPath g) :
    ∀ t, lab (g t test) = lab (g t0 test) := by
  let p : I → Z := fun t => g t test
  have hp : Continuous p := (continuous_eval_const (F:=C(Z,Z)) test).comp hg
  have hq (t) := local_positive _ (local_transport (g t) _ test_local)
  have hl : Continuous (lab ∘ p) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have H : ContinuousAt lab (p t) := lab_contAt _ (hq t).1
    exact ContinuousAt.comp (f:=p) H hp.continuousAt
  exact const_of_isolated (lab ∘ p) hl (fun t => isolated_of_pos _ (hq t).2)
noncomputable def F (t : I) : C(Z,Z) := coneMap (f t)
lemma F_cont : Continuous F := coneMap_cont.comp f_cont
lemma cone_endpoint (q : Z) (t : I) (h : dist q (pack (base t) half) < 1/8) :
    |(lab q).val.1 - t.val| < 1/2 := by
  let x := lab q
  let s := ht q
  have E : q = pack x s := (pack_lab q).symm
  rw [E] at h
  change max (max |s.val*x.val.1-(1/2)*t.val| |s.val*x.val.2-(1/2)*0|) |s.val-1/2| < 1/8 at h
  have hx : |s.val*x.val.1-(1/2)*t.val| < 1/8 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h
  have hs : |s.val-1/2| < 1/8 := (le_max_right _ _).trans_lt h
  have xs : |x.val.1| ≤ 1 := by rw [abs_of_nonneg (bounds x.property).1.1]; exact (bounds x.property).1.2
  have H : |(1/2:ℝ)*(x.val.1-t.val)| ≤ |s.val*x.val.1-(1/2)*t.val| + |s.val-1/2| := by
    have EE : (1/2:ℝ)*(x.val.1-t.val) = (s.val*x.val.1-(1/2)*t.val)-(s.val-1/2)*x.val.1 := by ring
    rw [EE]
    have H := abs_sub_le (s.val*x.val.1-(1/2)*t.val) 0 ((s.val-1/2)*x.val.1)
    rw [sub_zero,zero_sub,abs_neg] at H
    refine H.trans ?_
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left xs (abs_nonneg _)).trans_eq (mul_one _))
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at H
  change |x.val.1-t.val| < _
  linarith
lemma F_obstruction (g : I → Z ≃ₜ Z) (hg : ContinuousHomeoPath g) :
    ∃ t, 1/8 ≤ dist ((g t).toContinuousMap) (F t) := by
  by_contra! H
  have e0 := (ContinuousMap.dist_apply_le_dist (f:=(g t0).toContinuousMap) (g:=F t0) test).trans_lt (H t0)
  have e1 := (ContinuousMap.dist_apply_le_dist (f:=(g t1).toContinuousMap) (g:=F t1) test).trans_lt (H t1)
  change dist (g t0 test) (coneFn (f t0) (pack (z 0) half)) < _ at e0
  change dist (g t1 test) (coneFn (f t1) (pack (z 0) half)) < _ at e1
  rw [cone_pack,show f t0 (z 0)=base t0 from move_zero _] at e0
  rw [cone_pack,show f t1 (z 0)=base t1 from move_zero _] at e1
  have a := cone_endpoint _ t0 e0
  have b := cone_endpoint _ t1 e1
  rw [labels_constant g hg t1] at b
  change |(lab (g t0 test)).val.1 - 0| < _ at a
  change |(lab (g t0 test)).val.1 - 1| < _ at b
  have A := (abs_lt.mp a).2
  have B := (abs_lt.mp b).1
  linarith
end NearIso
