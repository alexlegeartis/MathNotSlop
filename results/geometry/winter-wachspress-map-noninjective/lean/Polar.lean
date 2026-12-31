import Interior

set_option autoImplicit false
noncomputable section
open Set
namespace WinterW

abbrev V2 := ℝ×ℝ

def AA (y t:ℝ):ℝ:=1-(1-y)*t
def BB (y t:ℝ):ℝ:=1+(1+y)*t

lemma L_mul {y:ℝ}(hy:y∈Ioo (-hi) hi):(hi-y)*L y=1:=by
  unfold L
  field_simp [ne_of_gt (sub_pos.mpr hy.2)]
lemma M_mul {y:ℝ}(hy:y∈Ioo (-hi) hi):(hi+y)*M y=1:=by
  unfold M
  field_simp [show hi+y≠0 by linarith [hy.1]]

lemma AA_L {y:ℝ}(hy:y∈Ioo (-hi) hi):AA y (L y)=eta*L y:=by
  have H:=L_mul hy
  unfold AA
  dsimp [hi] at H
  nlinarith
lemma AA_M {y:ℝ}(hy:y∈Ioo (-hi) hi):AA y (-M y)=(2+eta)*M y:=by
  have H:=M_mul hy
  unfold AA
  dsimp [hi] at H
  nlinarith
lemma BB_L {y:ℝ}(hy:y∈Ioo (-hi) hi):BB y (L y)=(2+eta)*L y:=by
  have H:=L_mul hy
  unfold BB
  dsimp [hi] at H
  nlinarith
lemma BB_M {y:ℝ}(hy:y∈Ioo (-hi) hi):BB y (-M y)=eta*M y:=by
  have H:=M_mul hy
  unfold BB
  dsimp [hi] at H
  nlinarith

/-- On the IVT interval [-1,1], both widths are strictly positive. -/
lemma AA_pos {y t:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(ht:t∈Icc (-M y) (L y)):
    0<AA y t:=by
  have H:=mul_le_mul_of_nonneg_left ht.2 (show 0≤1-y by linarith [hy1.2])
  have HP:0<AA y (L y):=by rw [AA_L hy];exact mul_pos eta_pos (L_pos hy)
  unfold AA at *
  linarith
lemma BB_pos {y t:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(ht:t∈Icc (-M y) (L y)):
    0<BB y t:=by
  have H:=mul_le_mul_of_nonneg_left ht.1 (show 0≤1+y by linarith [hy1.1])
  have HP:0<BB y (-M y):=by rw [BB_M hy];exact mul_pos eta_pos (M_pos hy)
  unfold BB at *
  linarith

def polar3 (x:V3):Set V3:={u | ∀ i,dot3 (p i-x) u≤1}
def dualFacet3 (x:V3)(i:Lab):Set V3:={u | u∈polar3 x ∧ dot3 (p i-x) u=1}

def Ucoord (u:V3):ℝ:=u.1+u.2.2
def Vcoord (u:V3):ℝ:=u.1-u.2.2

lemma dp0 (y:ℝ)(u:V3):dot3 (p 0-axis y) u=Ucoord u+(1-y)*u.2.1:=by
  rcases u with ⟨x,t,z⟩;simp [dot3,axis,Ucoord];ring
lemma dp2 (y:ℝ)(u:V3):dot3 (p 2-axis y) u= -Ucoord u+(1-y)*u.2.1:=by
  rcases u with ⟨x,t,z⟩;simp [dot3,axis,Ucoord];ring
lemma dp1 (y:ℝ)(u:V3):dot3 (p 1-axis y) u=Vcoord u-(1+y)*u.2.1:=by
  rcases u with ⟨x,t,z⟩;simp [dot3,axis,Vcoord];ring
lemma dp3 (y:ℝ)(u:V3):dot3 (p 3-axis y) u= -Vcoord u-(1+y)*u.2.1:=by
  rcases u with ⟨x,t,z⟩;simp [dot3,axis,Vcoord];ring
lemma dp4 (y:ℝ)(u:V3):dot3 (p 4-axis y) u=(hi-y)*u.2.1:=by
  rcases u with ⟨x,t,z⟩;simp [dot3,axis]
lemma dp5 (y:ℝ)(u:V3):dot3 (p 5-axis y) u= -(hi+y)*u.2.1:=by
  rcases u with ⟨x,t,z⟩;simp [dot3,axis];ring <;> simp

/-- Exact ordinary dual of the translated convex hull, described
through the six vertex inequalities. The polar of the convex hull
is the same since a linear functional respects convex combinations. -/
theorem polar_axis {y:ℝ}(hy:y∈Ioo (-hi) hi)(u:V3):
    u∈polar3 (axis y)↔
      u.2.1∈Icc (-M y) (L y) ∧ |Ucoord u|≤AA y u.2.1 ∧ |Vcoord u|≤BB y u.2.1:=by
  have hp:0<hi-y:=sub_pos.mpr hy.2
  have hm:0<hi+y:=by linarith [hy.1]
  constructor
  · intro h
    change ∀ i,dot3 (p i-axis y) u≤1 at h
    have H0:=h 0; have H1:=h 1; have H2:=h 2
    have H3:=h 3; have H4:=h 4; have H5:=h 5
    rw [dp0] at H0;rw [dp1] at H1;rw [dp2] at H2
    rw [dp3] at H3;rw [dp4] at H4;rw [dp5] at H5
    refine ⟨⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
    · have H:(-u.2.1)≤1/(hi+y):=(le_div_iff₀ hm).mpr (by nlinarith [H5])
      unfold M
      linarith
    · exact (le_div_iff₀ hp).mpr (by nlinarith [H4])
    · unfold AA;linarith
    · unfold AA;linarith
    · unfold BB;linarith
    · unfold BB;linarith
  · rintro ⟨ht,hU,hV⟩
    have HU:=abs_le.mp hU
    have HV:=abs_le.mp hV
    have H4: (hi-y)*u.2.1≤1:=by nlinarith [(le_div_iff₀ hp).mp ht.2]
    have H5: -(hi+y)*u.2.1≤1:=by
      have hh:(-u.2.1)≤M y:=by linarith [ht.1]
      nlinarith [(le_div_iff₀ hm).mp hh]
    change ∀ i,dot3 (p i-axis y) u≤1
    intro i
    fin_cases i
    · change dot3 (p 0-axis y) u≤1
      rw [dp0];unfold AA at HU;linarith [HU.2]
    · change dot3 (p 1-axis y) u≤1
      rw [dp1];unfold BB at HV;linarith [HV.2]
    · change dot3 (p 2-axis y) u≤1
      rw [dp2];unfold AA at HU;linarith [HU.1]
    · change dot3 (p 3-axis y) u≤1
      rw [dp3];unfold BB at HV;linarith [HV.1]
    · change dot3 (p 4-axis y) u≤1
      rwa [dp4]
    · change dot3 (p 5-axis y) u≤1
      rwa [dp5]

/-- Linear map from three scalar coordinates, and its exact determinant. -/
def lin3 (u v w:V3)(x:V3):V3:=x.1•u+x.2.1•v+x.2.2•w
def det3 (u v w:V3):ℝ:=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1)-
  v.1*(u.2.1*w.2.2-u.2.2*w.2.1)+
  w.1*(u.2.1*v.2.2-u.2.2*v.2.1)

lemma lin3_smul (u v w x:V3)(t:ℝ):lin3 u v w (t•x)=t•lin3 u v w x:=by
  rcases u with ⟨a,b,c⟩;rcases v with ⟨d,e,f⟩;rcases w with ⟨g,h,i⟩
  rcases x with ⟨X,Y,Z⟩
  ext <;> simp [lin3] <;> ring

def cone (F:Set V3):Set V3:={x | ∃ t∈Icc (0:ℝ) 1,∃ v∈F,x=t•v}
def pyramid3 (B:Set V2)(h:ℝ):Set V3:=cone ((fun b:V2=>(b.1,b.2,h)) '' B)
def cone3 (x:V3)(i:Lab):Set V3:=cone (dualFacet3 x i)

lemma cone_image (f:V3→V3)(hf:∀ (x:V3)(t:ℝ),f (t•x)=t•f x)(F:Set V3):
    cone (f '' F)=f '' cone F:=by
  ext x
  constructor
  · rintro ⟨t,ht,u,⟨v,hv,rfl⟩,he⟩
    exact ⟨t•v,⟨t,ht,v,hv,rfl⟩,(hf v t).trans he.symm⟩
  · rintro ⟨u,⟨t,ht,v,hv,rfl⟩,rfl⟩
    exact ⟨t,ht,f v,⟨v,hv,rfl⟩,hf v t⟩

def trapA (y:ℝ):Set V2:={b | b.1∈Icc (-M y) (L y) ∧ |b.2|≤BB y b.1}
def trapB (y:ℝ):Set V2:={b | b.1∈Icc (-M y) (L y) ∧ |b.2|≤AA y b.1}
def rectE (y h:ℝ):Set V2:={b | |b.1|≤AA y h ∧ |b.2|≤BB y h}

/-- Three basis vectors for each polar side facet, each vertical polar
facet, and their transforms of area/volume. The sign is ±1. -/
def aBasis (y s:ℝ):V3:=(-s*(1-y)/2,1,-s*(1-y)/2)
def aSecond:V3:=(1/2,0,-1/2)
def aThird (s:ℝ):V3:=(s/2,0,s/2)
def bBasis (y s:ℝ):V3:=(s*(1+y)/2,1,-s*(1+y)/2)
def bSecond:V3:=(1/2,0,1/2)
def bThird (s:ℝ):V3:=(s/2,0,-s/2)
def eFirst:V3:=(1/2,0,1/2)
def eSecond:V3:=(1/2,0,-1/2)
def eThird:V3:=(0,1,0)

def fA (y s:ℝ):V3→V3:=lin3 (aBasis y s) aSecond (aThird s)
def fB (y s:ℝ):V3→V3:=lin3 (bBasis y s) bSecond (bThird s)
def fE : V3→V3:=lin3 eFirst eSecond eThird

lemma fA_coords (y s:ℝ)(v:V3):
    (fA y s v).2.1=v.1 ∧ Ucoord (fA y s v)=s*(v.2.2-(1-y)*v.1) ∧ Vcoord (fA y s v)=v.2.1:=by
  rcases v with ⟨t,w,h⟩
  simp [fA,lin3,aBasis,aSecond,aThird,Ucoord,Vcoord]
  constructor <;> ring
lemma fB_coords (y s:ℝ)(v:V3):
    (fB y s v).2.1=v.1 ∧ Ucoord (fB y s v)=v.2.1 ∧ Vcoord (fB y s v)=s*(v.2.2+(1+y)*v.1):=by
  rcases v with ⟨t,w,h⟩
  simp [fB,lin3,bBasis,bSecond,bThird,Ucoord,Vcoord]
  constructor <;> ring
lemma fE_coords (v:V3):
    (fE v).2.1=v.2.2 ∧ Ucoord (fE v)=v.1 ∧ Vcoord (fE v)=v.2.1:=by
  rcases v with ⟨u,v,t⟩
  simp [fE,lin3,eFirst,eSecond,eThird,Ucoord,Vcoord]
  constructor <;> ring

lemma coords_inj {u v:V3}(hy:u.2.1=v.2.1)(hU:Ucoord u=Ucoord v)(hV:Vcoord u=Vcoord v):u=v:=by
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨x',y',z'⟩
  simp only [Ucoord,Vcoord,Prod.fst,Prod.snd] at hU hV hy
  ext <;> simp <;> linarith

lemma det_A (y s:ℝ):det3 (aBasis y s) aSecond (aThird s)= -s/2:=by
  simp [det3,aBasis,aSecond,aThird];ring
lemma det_B (y s:ℝ):det3 (bBasis y s) bSecond (bThird s)=s/2:=by
  simp [det3,bBasis,bSecond,bThird];ring
lemma det_E:det3 eFirst eSecond eThird=1/2:=by norm_num [det3,eFirst,eSecond,eThird]

#print axioms polar_axis
#print axioms cone_image
#print axioms fA_coords
end WinterW
