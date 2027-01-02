import FeatureCenters
open Set Finset Function
namespace Edmonds
noncomputable section
/-- Finite exact interpolation by products of squared distances. -/
def lag {Z : Type*} [MetricSpace Z] [DecidableEq Z] (s : Finset Z) (z y : Z) :=
  ∏ h∈s.erase z, dist y h ^ 2 / dist z h ^ 2
lemma lag_cont {Z : Type*} [MetricSpace Z] [DecidableEq Z] (s : Finset Z) (z : Z) : Continuous (lag s z) := by
  unfold lag
  exact continuous_finsetProd _ fun h _=>by fun_prop
lemma lag_same {Z : Type*} [MetricSpace Z] [DecidableEq Z] (s : Finset Z) (z : Z) :
    lag s z z=1 := by
  unfold lag
  apply prod_eq_one
  intro h hh
  exact div_self (pow_ne_zero _ (dist_ne_zero.mpr (ne_of_mem_erase hh).symm))
lemma lag_other {Z : Type*} [MetricSpace Z] [DecidableEq Z] {s : Finset Z} {z y : Z}
    (hy : y∈s) (hne : y≠z) : lag s z y=0 := by
  unfold lag
  apply prod_eq_zero (mem_erase.mpr ⟨hne,hy⟩)
  simp
lemma interpolate {Z : Type*} [MetricSpace Z] [DecidableEq Z] (s : Finset Z) (a : Z→ℝ) :
    ∃ q : Z→ℝ, Continuous q ∧ ∀ z∈s,q z=a z := by
  refine ⟨fun y=>∑ z∈s,a z*lag s z y,continuous_finsetSum _ (fun z hz=>(lag_cont s z).const_mul _),?_⟩
  intro z hz
  change (∑ y∈s,a y*lag s y z)=a z
  rw [sum_eq_single z]
  · simp [lag_same]
  · intro y hy hne
    rw [lag_other hz hne.symm,mul_zero]
  · exact fun h=>(h hz).elim
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
lemma tag_interpolate (v : I→V) (lamb : I→ℝ)
    (h : ∀ i j,tag v i=tag v j → lamb i=lamb j) :
    ∃ q : (Test I→ℝ)→ℝ, Continuous q ∧ ∀ i,q (tag v i)=lamb i := by
  classical
  let s : Finset (Test I→ℝ) := Finset.univ.image (tag v)
  let a (z : Test I→ℝ) := if h : ∃ i,tag v i=z then lamb (Classical.choose h) else 0
  have ha (i : I) : a (tag v i)=lamb i := by
    unfold a
    have H : ∃ j,tag v j=tag v i := ⟨i,rfl⟩
    rw [dif_pos H]
    exact h _ _ (Classical.choose_spec H)
  obtain ⟨q,hq,he⟩ := interpolate s a
  exact ⟨q,hq,fun i=>(he _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)).trans (ha i)⟩
def qWt (q : (Test I→ℝ)→ℝ) (v : I→V) (i : I) :=
  gw I i+q (tag v i)-(Fintype.card I:ℝ)⁻¹*(∑ j,q (tag v j))
def qCenter (q : (Test I→ℝ)→ℝ) (v : I→V) := comb (qWt q v) v
lemma qWt_sum (q : (Test I→ℝ)→ℝ) (v : I→V) : ∑ i,qWt q v i=1 := by
  unfold qWt
  rw [sum_sub_distrib,sum_add_distrib,gw_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp [(card_pos_real (I:=I)).ne']
  <;> ring
lemma qWt_relabel (q : (Test I→ℝ)→ℝ) (v : I→V) (e : Equiv.Perm I) (i : I) :
    qWt q (v∘e) i=qWt q v (e i) := by
  unfold qWt
  simp only [tag_relabel]
  have H := Fintype.sum_equiv e (fun j=>q (tag v (e j))) (fun j=>q (tag v j)) (fun _=>rfl)
  rw [H]
  rfl
lemma qWt_sim (q : (Test I→ℝ)→ℝ) (v : I→V) (f : V→ᵃ[ℝ] V) (hf : Similar f) (i : I) :
    qWt q (f∘v) i=qWt q v i := by unfold qWt; simp only [tag_sim v f hf]
lemma qWt_cont {q : (Test I→ℝ)→ℝ} (hq : Continuous q) (i : I) :
    ContinuousOn (fun v:I→V=>qWt q v i) (Domain I V) := by
  unfold qWt
  exact ((hq.comp_continuousOn (tag_cont i)).const_add _).sub
    ((continuousOn_finsetSum _ fun j _=>hq.comp_continuousOn (tag_cont j)).const_mul _)
lemma q_center {q : (Test I→ℝ)→ℝ} (hq : Continuous q) : Center (qCenter (V:=V) q) :=
  center_weights (qWt q) (qWt_sum q) (qWt_cont hq) (qWt_relabel q) (qWt_sim q)
lemma qCenter_at {q : (Test I→ℝ)→ℝ} {v : I→V} {lamb : I→ℝ} (hlamb : ∑ i,lamb i=1)
    (hq : ∀ i,q (tag v i)=lamb i) : qCenter q v=comb lamb v := by
  unfold qCenter
  congr 1
  funext i
  simp only [qWt,hq,hlamb,mul_one,gw]
  ring
end
end Edmonds
