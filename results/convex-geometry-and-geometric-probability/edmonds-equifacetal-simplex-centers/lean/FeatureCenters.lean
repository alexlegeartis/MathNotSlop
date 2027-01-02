import GeometryBase
open Finset Set Function
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def base (I : Type*) [Nonempty I] : I := Classical.choice inferInstance
def tag (v : I→V) (i : I) : Test I→ℝ := feat (W v) (base I) i
lemma tag_nonneg (v : I→V) (i : I) (a : Test I) : 0≤tag v i a := feat_nonneg (W_nonneg v) _ _ _
lemma tag_relabel (v : I→V) (e : Equiv.Perm I) (i : I) : tag (v∘e) i=tag v (e i) := by
  funext a
  unfold tag
  rw [W_relabel,feat_relabel]
lemma tag_sim (v : I→V) (f : V→ᵃ[ℝ] V) (hf : Similar f) (i : I) :
    tag (f∘v) i=tag v i := by unfold tag; rw [W_sim v f hf]
lemma tag_equiv {v : I→V} (hv : AffineIndependent ℝ v) (i j : I) :
    tag v i=tag v j ↔ ∃ e : Equiv.Perm I, e i=j ∧ Auto v e := by
  constructor
  · intro h
    obtain ⟨e,hij,he⟩ := feat_sep (congrFun h)
    exact ⟨e,hij,(W_auto hv e).mp he⟩
  · rintro ⟨e,hij,he⟩
    funext a
    exact feat_orbit ((W_auto hv e).mpr he) hij a
lemma tag_cont (i : I) : ContinuousOn (fun v:I→V=>tag v i) (Domain I V) := by
  apply continuousOn_pi.mpr
  intro a
  unfold tag feat
  apply continuousOn_finsetProd
  intro σ _
  apply ContinuousOn.const_add
  unfold enc
  apply continuousOn_finsetSum
  intro k _
  unfold wvec
  exact (W_cont _ _).mul_const _
/-- A common center construction from continuous, affine-covariant barycentric weights. -/
lemma center_weights (w : (I→V)→I→ℝ)
    (hs : ∀ v,∑ i,w v i=1)
    (hc : ∀ i,ContinuousOn (fun v=>w v i) (Domain I V))
    (hr : ∀ v (e : Equiv.Perm I) i,w (v∘e) i=w v (e i))
    (hf : ∀ v (f : V→ᵃ[ℝ] V), Similar f → ∀ i,w (f∘v) i=w v i) :
    Center (fun v=>comb (w v) v) := by
  refine ⟨?_,fun v _=>comb_in_span (hs v),?_,?_⟩
  · unfold comb
    apply continuousOn_finsetSum
    intro i _
    exact (hc i).smul (continuous_apply i).continuousOn
  · intro v hv e
    have H : w (v∘e)=w v∘e := funext (hr v e)
    change comb (w (v∘e)) (v∘e)=comb (w v) v
    rw [H]
    exact comb_relabel v (w v) e
  · intro v hv f h
    have H : w (f∘v)=w v := funext (hf v f h)
    change comb (w (f∘v)) (f∘v)=f (comb (w v) v)
    rw [H]
    exact comb_affine (hs v) f
lemma bary_center : Center (bary (I:=I) (V:=V)) :=
  center_weights (fun _=>gw I) (fun _=>gw_sum) (fun _=>continuous_const.continuousOn)
    (fun _ _ _=>rfl) (fun _ _ _ _=>rfl)
def posWt (v : I→V) (a : Test I) (i : I) := 1+tag v i a
def denWt (v : I→V) (a : Test I) := ∑ i,posWt v a i
def wt (v : I→V) (a : Test I) (i : I) := posWt v a i/denWt v a
def testCenter (a : Test I) (v : I→V) := comb (fun i=>wt v a i) v
lemma posWt_pos (v : I→V) (a : Test I) (i : I) : 0<posWt v a i := by
  unfold posWt
  linarith [tag_nonneg v i a]
lemma denWt_pos (v : I→V) (a : Test I) : 0<denWt v a := univ.sum_pos (fun i _=>posWt_pos v a i) univ_nonempty
lemma wt_sum (v : I→V) (a : Test I) : ∑ i,wt v a i=1 := by
  unfold wt
  rw [←sum_div]
  exact div_self (denWt_pos v a).ne'
lemma denWt_relabel (v : I→V) (a : Test I) (e : Equiv.Perm I) : denWt (v∘e) a=denWt v a := by
  unfold denWt posWt
  exact Fintype.sum_equiv e _ _ fun i=>by rw [tag_relabel]
lemma wt_relabel (v : I→V) (a : Test I) (e : Equiv.Perm I) (i : I) :
    wt (v∘e) a i=wt v a (e i) := by unfold wt posWt; rw [tag_relabel,denWt_relabel]
lemma wt_sim (v : I→V) (a : Test I) (f : V→ᵃ[ℝ] V) (hf : Similar f) (i : I) :
    wt (f∘v) a i=wt v a i := by unfold wt denWt posWt; simp only [tag_sim v f hf]
lemma wt_cont (a : Test I) (i : I) : ContinuousOn (fun v:I→V=>wt v a i) (Domain I V) := by
  have H (j : I) : ContinuousOn (fun v:I→V=>posWt v a j) (Domain I V) := by
    exact ((continuous_apply a).comp_continuousOn (tag_cont j)).const_add 1
  unfold wt
  apply (H i).div (continuousOn_finsetSum _ fun i _=>H i)
  intro v hv
  exact (denWt_pos v a).ne'
lemma test_center (a : Test I) : Center (testCenter (V:=V) a) :=
  center_weights (fun v i=>wt v a i) (fun v=>wt_sum v a) (wt_cont a)
    (fun v e i=>wt_relabel v a e i) (fun v f hf i=>wt_sim v a f hf i)
lemma test_eq_bary_iff {v : I→V} (hv : AffineIndependent ℝ v) (a : Test I) :
    testCenter a v=bary v ↔ ∀ i j,tag v i a=tag v j a := by
  constructor
  · intro h i j
    have H := comb_inj hv (wt_sum v a) gw_sum h
    have hi := congrFun H i
    have hj := congrFun H j
    have E : wt v a i=wt v a j := hi.trans hj.symm
    unfold wt posWt at E
    linarith only [(div_left_inj' (denWt_pos v a).ne').mp E]
  · intro h
    let x := posWt v a (base I)
    have hx : 0<x := posWt_pos _ _ _
    have hd : denWt v a=(Fintype.card I:ℝ)*x := by
      unfold denWt
      calc
        _ = ∑ i:I,x := sum_congr rfl fun i _=>by simp only [x,posWt,h i (base I)]
        _ = _ := by simp
    have E : (fun i=>wt v a i)=gw I := by
      funext i
      unfold wt gw
      have hi : posWt v a i=x := by simp only [x,posWt,h i (base I)]
      rw [hi,hd]
      field_simp [hx.ne',(card_pos_real (I:=I)).ne']
    exact congrArg (fun z=>comb z v) E
def family (a : Option (Test I)) (v : I→V) := match a with
  | none => bary v
  | some a => testCenter a v
lemma family_center (a : Option (Test I)) : Center (family (V:=V) a) := by
  cases a with
  | none => exact bary_center
  | some a => exact test_center a
theorem finite_family_transitive {v : I→V} (hv : AffineIndependent ℝ v) :
    (∀ a : Option (Test I), family a v=bary v) ↔ Transitive v := by
  constructor
  · intro h i j
    apply (tag_equiv hv i j).mp
    funext a
    exact (test_eq_bary_iff hv a).mp (h (some a)) i j
  · intro h a
    cases a with
    | none => rfl
    | some a =>
      apply (test_eq_bary_iff hv a).mpr
      intro i j
      exact congrFun ((tag_equiv hv i j).mpr (h i j)) a
end
end Edmonds
