import Polar

set_option autoImplicit false
noncomputable section
open Set
namespace WinterW

def faceA (y s:ℝ):Set V3:={u | u∈polar3 (axis y) ∧ s*Ucoord u+(1-y)*u.2.1=1}
def faceB (y s:ℝ):Set V3:={u | u∈polar3 (axis y) ∧ s*Vcoord u-(1+y)*u.2.1=1}
def faceE (y h:ℝ):Set V3:={u | u∈polar3 (axis y) ∧ u.2.1=h}

lemma sign_sq {s:ℝ}(hs:s=1∨s= -1):s*s=1:=by rcases hs with rfl|rfl <;> norm_num
lemma sign_abs {s:ℝ}(hs:s=1∨s= -1):|s|=1:=by rcases hs with rfl|rfl <;> norm_num

lemma face_A_image {y s:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(hs:s=1∨s= -1):
    faceA y s=fA y s '' ((fun b:V2=>(b.1,b.2,(1:ℝ))) '' trapA y):=by
  ext u
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨ht,hU,hV⟩:=(polar_axis hy u).mp hp
    have H:Ucoord u=s*AA y u.2.1:=by
      rcases hs with rfl|rfl <;> unfold AA <;> linarith
    let v:V3:=(u.2.1,Vcoord u,1)
    have hv:v∈(fun b:V2=>(b.1,b.2,(1:ℝ))) '' trapA y:=
      ⟨(u.2.1,Vcoord u),⟨ht,hV⟩,rfl⟩
    refine ⟨v,hv,?_⟩
    obtain ⟨H1,H2,H3⟩:=fA_coords y s v
    exact coords_inj H1 (H2.trans H.symm) H3
  · rintro ⟨v,⟨b,⟨ht,hV⟩,rfl⟩,rfl⟩
    obtain ⟨H1,H2,H3⟩:=fA_coords y s (b.1,b.2,1)
    change (fA y s (b.1,b.2,1))∈polar3 (axis y) ∧ _
    refine ⟨(polar_axis hy _).mpr ⟨?_,?_,?_⟩,?_⟩
    · rwa [H1]
    · rw [H1,H2]
      change |s*AA y b.1|≤AA y b.1
      rw [abs_mul,sign_abs hs,one_mul,abs_of_pos (AA_pos hy hy1 ht)]
    · rwa [H1,H3]
    · change s*Ucoord (fA y s (b.1,b.2,1))+(1-y)*(fA y s (b.1,b.2,1)).2.1=1
      rw [H1,H2,←mul_assoc,sign_sq hs]
      ring

lemma face_B_image {y s:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(hs:s=1∨s= -1):
    faceB y s=fB y s '' ((fun b:V2=>(b.1,b.2,(1:ℝ))) '' trapB y):=by
  ext u
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨ht,hU,hV⟩:=(polar_axis hy u).mp hp
    have H:Vcoord u=s*BB y u.2.1:=by
      rcases hs with rfl|rfl <;> unfold BB <;> linarith
    let v:V3:=(u.2.1,Ucoord u,1)
    have hv:v∈(fun b:V2=>(b.1,b.2,(1:ℝ))) '' trapB y:=
      ⟨(u.2.1,Ucoord u),⟨ht,hU⟩,rfl⟩
    refine ⟨v,hv,?_⟩
    obtain ⟨H1,H2,H3⟩:=fB_coords y s v
    exact coords_inj H1 H2 (H3.trans H.symm)
  · rintro ⟨v,⟨b,⟨ht,hU⟩,rfl⟩,rfl⟩
    obtain ⟨H1,H2,H3⟩:=fB_coords y s (b.1,b.2,1)
    change (fB y s (b.1,b.2,1))∈polar3 (axis y) ∧ _
    refine ⟨(polar_axis hy _).mpr ⟨?_,?_,?_⟩,?_⟩
    · rwa [H1]
    · rwa [H1,H2]
    · rw [H1,H3]
      change |s*BB y b.1|≤BB y b.1
      rw [abs_mul,sign_abs hs,one_mul,abs_of_pos (BB_pos hy hy1 ht)]
    · change s*Vcoord (fB y s (b.1,b.2,1))-(1+y)*(fB y s (b.1,b.2,1)).2.1=1
      rw [H1,H3,←mul_assoc,sign_sq hs]
      ring

lemma face_E_image {y h:ℝ}(hy:y∈Ioo (-hi) hi)(ht:h∈Icc (-M y) (L y)):
    faceE y h=fE '' ((fun b:V2=>(b.1,b.2,h)) '' rectE y h):=by
  ext u
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨ht',hU,hV⟩:=(polar_axis hy u).mp hp
    have H1:u.2.1=h:=he
    rw [H1] at hU hV
    let v:V3:=(Ucoord u,Vcoord u,h)
    refine ⟨v,⟨(Ucoord u,Vcoord u),⟨hU,hV⟩,rfl⟩,?_⟩
    obtain ⟨h1,h2,h3⟩:=fE_coords v
    exact coords_inj (h1.trans H1.symm) h2 h3
  · rintro ⟨v,⟨b,⟨hU,hV⟩,rfl⟩,rfl⟩
    obtain ⟨h1,h2,h3⟩:=fE_coords (b.1,b.2,h)
    refine ⟨(polar_axis hy _).mpr ⟨?_,?_,?_⟩,h1⟩
    · rwa [h1]
    · rwa [h1,h2]
    · rwa [h1,h3]

lemma facet0 (y:ℝ):dualFacet3 (axis y) 0=faceA y 1:=by
  ext u
  change (_∧dot3 (p 0-axis y) u=1)↔(_∧(1:ℝ)*Ucoord u+(1-y)*u.2.1=1)
  rw [dp0]
  simp
lemma facet2 (y:ℝ):dualFacet3 (axis y) 2=faceA y (-1):=by
  ext u
  change (_∧dot3 (p 2-axis y) u=1)↔(_∧(-1:ℝ)*Ucoord u+(1-y)*u.2.1=1)
  rw [dp2]
  simp
lemma facet1 (y:ℝ):dualFacet3 (axis y) 1=faceB y 1:=by
  ext u
  change (_∧dot3 (p 1-axis y) u=1)↔(_∧(1:ℝ)*Vcoord u-(1+y)*u.2.1=1)
  rw [dp1]
  simp
lemma facet3 (y:ℝ):dualFacet3 (axis y) 3=faceB y (-1):=by
  ext u
  change (_∧dot3 (p 3-axis y) u=1)↔(_∧(-1:ℝ)*Vcoord u-(1+y)*u.2.1=1)
  rw [dp3]
  simp
lemma facet4 {y:ℝ}(hy:y∈Ioo (-hi) hi):dualFacet3 (axis y) 4=faceE y (L y):=by
  ext u
  change (_∧dot3 (p 4-axis y) u=1)↔(_∧u.2.1=L y)
  rw [dp4]
  have h:=L_mul hy
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨hp,?_⟩
    exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hy.2)) (he.trans h.symm)
  · rintro ⟨hp,he⟩
    exact ⟨hp,he.symm▸h⟩
lemma facet5 {y:ℝ}(hy:y∈Ioo (-hi) hi):dualFacet3 (axis y) 5=faceE y (-M y):=by
  ext u
  change (_∧dot3 (p 5-axis y) u=1)↔(_∧u.2.1= -M y)
  rw [dp5]
  have h:=M_mul hy
  have hn: -(hi+y)≠0:=by linarith [hy.1]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨hp,?_⟩
    apply mul_left_cancel₀ hn
    nlinarith
  · rintro ⟨hp,he⟩
    exact ⟨hp,by rw [he];nlinarith⟩

lemma cone0 {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    cone3 (axis y) 0=fA y 1 '' pyramid3 (trapA y) 1:=by
  rw [cone3,facet0,face_A_image hy hy1 (Or.inl rfl)]
  exact cone_image _ (lin3_smul _ _ _) _
lemma cone2 {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    cone3 (axis y) 2=fA y (-1) '' pyramid3 (trapA y) 1:=by
  rw [cone3,facet2,face_A_image hy hy1 (Or.inr rfl)]
  exact cone_image _ (lin3_smul _ _ _) _
lemma cone1 {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    cone3 (axis y) 1=fB y 1 '' pyramid3 (trapB y) 1:=by
  rw [cone3,facet1,face_B_image hy hy1 (Or.inl rfl)]
  exact cone_image _ (lin3_smul _ _ _) _
lemma cone3_eq {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    cone3 (axis y) 3=fB y (-1) '' pyramid3 (trapB y) 1:=by
  rw [cone3,facet3,face_B_image hy hy1 (Or.inr rfl)]
  exact cone_image _ (lin3_smul _ _ _) _
lemma cone4 {y:ℝ}(hy:y∈Ioo (-hi) hi):
    cone3 (axis y) 4=fE '' pyramid3 (rectE y (L y)) (L y):=by
  have ht:L y∈Icc (-M y) (L y):=⟨by linarith [M_pos hy,L_pos hy],le_rfl⟩
  rw [cone3,facet4 hy,face_E_image hy ht]
  exact cone_image _ (lin3_smul _ _ _) _
lemma cone5 {y:ℝ}(hy:y∈Ioo (-hi) hi):
    cone3 (axis y) 5=fE '' pyramid3 (rectE y (-M y)) (-M y):=by
  have ht: -M y∈Icc (-M y) (L y):=⟨le_rfl,by linarith [M_pos hy,L_pos hy]⟩
  rw [cone3,facet5 hy,face_E_image hy ht]
  exact cone_image _ (lin3_smul _ _ _) _

#print axioms face_A_image
#print axioms face_B_image
#print axioms face_E_image
#print axioms cone0
#print axioms cone5
end WinterW
