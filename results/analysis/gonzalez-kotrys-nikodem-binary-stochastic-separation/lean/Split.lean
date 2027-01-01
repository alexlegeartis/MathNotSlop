import Base
open Finset Set Finsupp
noncomputable section
namespace StochSep
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma min_ratio {ι : Type*} (s : Finset ι) (a c : ι→ℝ)
    (ha : ∀ i∈s,0<a i) (hc : ∃ i∈s,0<c i) :
    ∃ t : ℝ, 0<t ∧ (∀ i∈s,0≤a i-t*c i) ∧ ∃ i∈s,a i-t*c i=0 := by
  classical
  let s' := s.filter (fun i=>0<c i)
  have he : s'.Nonempty := by
    obtain ⟨i,hi,hci⟩ := hc
    exact ⟨i,mem_filter.mpr ⟨hi,hci⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image s' (fun i=>a i/c i) he
  have hj' := mem_filter.mp hj
  let t := a j/c j
  have ht : 0<t := div_pos (ha j hj'.1) hj'.2
  refine ⟨t,ht,?_,j,hj'.1,?_⟩
  · intro i hi
    by_cases hci : 0<c i
    · have h := hmin i (mem_filter.mpr ⟨hi,hci⟩)
      change t≤a i/c i at h
      have H := (le_div_iff₀ hci).1 h
      linarith
    · have H := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hci)
      linarith [ha i hi]
  · unfold t
    rw [div_mul_cancel₀ _ hj'.2.ne',sub_self]

lemma both_signs {ι : Type*} {s : Finset ι} {c : ι→ℝ}
    (hs : ∑ i∈s,c i=0) (hn : ∃ i∈s,c i≠0) :
    (∃ i∈s,0<c i) ∧ (∃ i∈s,c i<0) := by
  obtain ⟨i,hi,hci⟩ := hn
  constructor
  · by_contra! h
    have H : ∀ j∈s,0≤ -c j := fun j hj=>neg_nonneg.mpr (h j hj)
    have Hs : ∑ j∈s,-c j=0 := by rw [sum_neg_distrib,hs,neg_zero]
    have H0 := (sum_eq_zero_iff_of_nonneg H).mp Hs i hi
    exact hci (neg_eq_zero.mp H0)
  · by_contra! h
    exact hci ((sum_eq_zero_iff_of_nonneg h).mp hs i hi)

lemma perturb {D : Set E} {f g : Weight E} (hf : Valid D f)
    (hg : g.support⊆f.support) (hm : mass g=0) (hc : center g=0) (t : ℝ)
    (hn : ∀ i∈f.support,0≤f i+t*g i)
    (hz : ∃ i∈f.support,f i+t*g i=0) :
    Valid D (f+t•g) ∧ center (f+t•g)=center f ∧ (f+t•g).support ⊂ f.support := by
  have hsub : (f+t•g).support⊆f.support := by
    intro i hi
    by_contra hif
    have hgi : i∉g.support := fun H=>hif (hg H)
    have h0 := Finsupp.notMem_support_iff.1 hif
    have h1 := Finsupp.notMem_support_iff.1 hgi
    have H := Finsupp.mem_support_iff.1 hi
    simp [Finsupp.add_apply,Finsupp.smul_apply,h0,h1] at H
  have hm' : mass (f+t•g)=1 := by simp [map_add,map_smul,hf.sum_one,hm]
  have hc' : center (f+t•g)=center f := by simp [map_add,map_smul,hc]
  have hv : Valid D (f+t•g) := ⟨fun i=>by
    by_cases hi : i∈f.support
    · simpa [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using hn i hi
    · have H := Finsupp.notMem_support_iff.1 (fun e=>hi (hsub e))
      rw [H],hm',fun i hi=>hf.points i (hsub hi)⟩
  refine ⟨hv,hc',Finset.ssubset_iff_subset_ne.2 ⟨hsub,?_⟩⟩
  obtain ⟨i,hi,hzero⟩ := hz
  intro e
  have H := Finsupp.mem_support_iff.1 (e.symm ▸ hi)
  apply H
  simpa [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using hzero

theorem split_weight [Module.Finite ℝ E] {D : Set E} {f : Weight E}
    (hf : Valid D f) (hcard : Module.finrank ℝ E+1<f.support.card) :
    ∃ (f₀ f₁ : Weight E) (θ : ℝ), Valid D f₀ ∧ Valid D f₁ ∧
      center f₀=center f ∧ center f₁=center f ∧
      f₀.support.card<f.support.card ∧ f₁.support.card<f.support.card ∧
      0≤θ ∧ θ≤1 ∧ blend θ f₀ f₁=f := by
  classical
  obtain ⟨c,hc,hm,hn⟩ := Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card (R:=ℝ) hcard
  let g : Weight E := Finsupp.onFinset f.support
    (fun i=>if i∈f.support then c i else 0) (by intro i hi; by_contra h; simp [h] at hi)
  have hgi (i : E) (hi : i∈f.support) : g i=c i := by
    change (if i∈f.support then c i else 0)=c i
    rw [if_pos hi]
  have hg : g.support⊆f.support := by
    intro i hi
    by_contra hn
    have H := Finsupp.mem_support_iff.1 hi
    change (if i∈f.support then c i else 0)≠0 at H
    exact H (if_neg hn)
  have hgm : mass g=0 := by
    rw [mass_extended g f.support hg]
    exact (sum_congr rfl hgi).trans hm
  have hgc : center g=0 := by
    rw [center_extended g f.support hg]
    exact (sum_congr rfl (fun i hi=>by rw [hgi i hi])).trans hc
  obtain ⟨hp,hmn⟩ := both_signs hm hn
  obtain ⟨m,hm0,hmineq,i,hi,hzero⟩ := min_ratio f.support f c (fun i hi=>hf.pos hi) hp
  obtain ⟨p,hp0,hpineq,j,hj,hzero'⟩ := min_ratio f.support f (fun i=>-c i) (fun i hi=>hf.pos hi)
    (by obtain ⟨j,hj,hj'⟩ := hmn; exact ⟨j,hj,neg_pos.mpr hj'⟩)
  have hminus := perturb hf hg hgm hgc (-m) (fun i hi=>by rw [hgi i hi]; linarith [hmineq i hi])
    ⟨i,hi,by rw [hgi i hi]; linarith⟩
  have hplus := perturb hf hg hgm hgc p (fun i hi=>by rw [hgi i hi]; linarith [hpineq i hi])
    ⟨j,hj,by rw [hgi j hj]; linarith⟩
  let θ := p/(m+p)
  have hθ : 0≤θ := (div_pos hp0 (add_pos hm0 hp0)).le
  have hθ1 : θ≤1 := (div_le_one (add_pos hm0 hp0)).mpr (by linarith)
  refine ⟨f+(-m)•g,f+p•g,θ,hminus.1,hplus.1,hminus.2.1,hplus.2.1,
    card_lt_card hminus.2.2,card_lt_card hplus.2.2,hθ,hθ1,?_⟩
  ext i
  rw [blend_apply]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  unfold θ
  field_simp [show m+p≠0 by positivity]
  <;> ring

end StochSep
