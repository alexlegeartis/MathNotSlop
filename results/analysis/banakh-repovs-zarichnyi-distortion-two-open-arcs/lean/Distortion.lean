import Open
open scoped NNReal ENNReal
open Set Metric Filter Topology
namespace BRZ
noncomputable section

abbrev UnitInterval := Ioo (0:ℝ) 1

variable {X:Type*} [MetricSpace X]

def third : UnitInterval := ⟨1/3,by constructor <;> norm_num⟩
def twoThird : UnitInterval := ⟨2/3,by constructor <;> norm_num⟩
lemma thirds_ne : third≠twoThird := by
  intro h; have H:=congrArg Subtype.val h; norm_num [third,twoThird] at H

/-- Literal two ratio sets for the Lipschitz constants of f and of its inverse
on its range. Only distinct source points occur; ENNReal allows unbounded ratios. -/
def ratioSet (f:UnitInterval→X) (rev:Bool) : Set ℝ≥0∞ :=
  {r | ∃ s t:UnitInterval, s≠t ∧
    r=ENNReal.ofReal (if rev then dist s t / dist (f s) (f t) else dist (f s) (f t) / dist s t)}

def lipForward (f:UnitInterval→X) : ℝ≥0∞ := sSup (ratioSet f false)
def lipBackward (f:UnitInterval→X) : ℝ≥0∞ := sSup (ratioSet f true)
def distortion (f:UnitInterval→X) : ℝ≥0∞ := lipForward f*lipBackward f

lemma forward_ge {f:UnitInterval→X} {s t:UnitInterval} (hst:s≠t) :
    ENNReal.ofReal (dist (f s) (f t)/dist s t)≤lipForward f := by
  apply le_sSup
  exact ⟨s,t,hst,rfl⟩

lemma backward_ge {f:UnitInterval→X} {s t:UnitInterval} (hst:s≠t) :
    ENNReal.ofReal (dist s t/dist (f s) (f t))≤lipBackward f := by
  apply le_sSup
  exact ⟨s,t,hst,rfl⟩

lemma forward_pos {f:UnitInterval→X} (hf:Function.Injective f) : 0<lipForward f :=
  (ENNReal.ofReal_pos.mpr (div_pos (dist_pos.mpr (hf.ne thirds_ne)) (dist_pos.mpr thirds_ne))).trans_le (forward_ge thirds_ne)

lemma backward_pos {f:UnitInterval→X} (hf:Function.Injective f) : 0<lipBackward f :=
  (ENNReal.ofReal_pos.mpr (div_pos (dist_pos.mpr thirds_ne) (dist_pos.mpr (hf.ne thirds_ne)))).trans_le (backward_ge thirds_ne)

/-- Harmless extension outside the open interval; all metric bounds are
restricted to that interval. -/
def extend (f:UnitInterval→X) (t:ℝ) : X :=
  if ht:t∈UnitInterval then f ⟨t,ht⟩ else f third

lemma extend_of_mem (f:UnitInterval→X) {t:ℝ} (ht:t∈UnitInterval) :
    extend f t=f ⟨t,ht⟩ := by simp [extend,ht]

lemma extend_subtype (f:UnitInterval→X) (t:UnitInterval) : extend f t=f t := by
  rw [extend_of_mem f t.property]

theorem control_of_distortion {f:UnitInterval→X} (hinj:Function.Injective f)
    (h:distortion f<2) : Nonempty (Control (extend f)) := by
  have pf:=forward_pos hinj
  have pb:=backward_pos hinj
  have ff : lipForward f≠∞ := by
    intro ht
    unfold distortion at h
    rw [ht,ENNReal.top_mul pb.ne'] at h
    exact (not_lt_of_ge le_top h)
  have fb : lipBackward f≠∞ := by
    intro ht
    unfold distortion at h
    rw [ht,ENNReal.mul_top pf.ne'] at h
    exact (not_lt_of_ge le_top h)
  let L : ℝ≥0 := (lipForward f).toNNReal
  let B : ℝ≥0 := (lipBackward f).toNNReal
  have eL:(L:ℝ≥0∞)=lipForward f:=ENNReal.coe_toNNReal ff
  have eB:(B:ℝ≥0∞)=lipBackward f:=ENNReal.coe_toNNReal fb
  have pL : 0<(L:ℝ) := by exact_mod_cast (show 0<(L:ℝ≥0∞) by rw [eL]; exact pf)
  have pB : 0<(B:ℝ) := by exact_mod_cast (show 0<(B:ℝ≥0∞) by rw [eB]; exact pb)
  have hLB : (L:ℝ)*(B:ℝ)<2 := by
    unfold distortion at h
    rw [←eL,←eB,←ENNReal.coe_mul] at h
    exact_mod_cast h
  have hRatio : (L:ℝ)<2*(1/(B:ℝ)) := by
    rw [mul_one_div]
    exact (lt_div_iff₀ pB).2 hLB
  refine ⟨⟨L,1/(B:ℝ),pL,one_div_pos.mpr pB,hRatio,?_,?_⟩⟩
  · intro s hs t ht
    by_cases hst:s=t
    · simp [hst]
    · let u:UnitInterval:=⟨s,hs⟩
      let v:UnitInterval:=⟨t,ht⟩
      have huv:u≠v := fun eq=>hst (congrArg Subtype.val eq)
      have hd : 0<dist (f u) (f v) := dist_pos.mpr (hinj.ne huv)
      have H := backward_ge (f:=f) huv
      rw [←eB] at H
      have H' : dist u v / dist (f u) (f v)≤(B:ℝ) := by
        exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 H
      have H'' := (div_le_iff₀ hd).mp H'
      have ee : dist u v=|s-t|:=Real.dist_eq _ _
      rw [ee] at H''
      rw [extend_of_mem f hs,extend_of_mem f ht,one_div, inv_mul_le_iff₀ pB]
      exact H''
  · intro s hs t ht
    by_cases hst:s=t
    · simp [hst]
    · let u:UnitInterval:=⟨s,hs⟩
      let v:UnitInterval:=⟨t,ht⟩
      have huv:u≠v := fun eq=>hst (congrArg Subtype.val eq)
      have H := forward_ge (f:=f) huv
      rw [←eL] at H
      have H' : dist (f u) (f v) / dist u v≤(L:ℝ) := by
        exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 H
      have H'' := (div_le_iff₀ (dist_pos.mpr huv)).mp H'
      have ee : dist u v=|s-t|:=Real.dist_eq _ _
      rw [ee] at H''
      rwa [extend_of_mem f hs,extend_of_mem f ht]

lemma range_extend (f:UnitInterval→X) : range f=(extend f) '' Ioo (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s,s.property,extend_subtype f s⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨⟨s,hs⟩,(extend_of_mem f hs).symm⟩

/-- The actual map from the source interval is an open embedding, not merely
a map whose image is open. The two Lipschitz bounds give the embedding part. -/
theorem open_embedding (f:UnitInterval→X) [LocallyConnectedSpace X] (hgp:GP1 X)
    (hinj:Function.Injective f) (hd:distortion f<2) : IsOpenEmbedding f := by
  obtain ⟨h⟩:=control_of_distortion hinj hd
  have hlip : LipschitzWith h.L f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have H:=h.upper s s.property t t.property
    rw [extend_subtype f s,extend_subtype f t] at H
    exact H
  have hanti : AntilipschitzWith ((1/h.ell).toNNReal) f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro s t
    have H:=h.lower s s.property t t.property
    rw [extend_subtype f s,extend_subtype f t] at H
    rw [Real.coe_toNNReal _ (one_div_nonneg.mpr h.ellpos.le),one_div,mul_comm,←div_eq_mul_inv]
    apply (le_div_iff₀ h.ellpos).2
    rw [show dist s t=|(s:ℝ)-(t:ℝ)| from Real.dist_eq _ _]
    simpa [mul_comm] using H
  refine ⟨hanti.isEmbedding hlip.continuous,?_⟩
  rw [range_extend]
  exact open_interval h hgp

end
end BRZ
