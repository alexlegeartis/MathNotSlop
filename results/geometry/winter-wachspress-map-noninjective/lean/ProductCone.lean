import Volume

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WinterW

section Generic
variable {E I:Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluation of every translated vertex against a direction,
with positive support away from the zero direction. -/
def GoodEval (a:I→E→ₗ[ℝ]ℝ):Prop:=∀ u:E,u≠0→∃ i:I,0<a i u
def EvalFacet (a:I→E→ₗ[ℝ]ℝ)(i:I):Set E:={u | (∀ j,a j u≤1) ∧ a i u=1}
def EvalCone (a:I→E→ₗ[ℝ]ℝ)(i:I):Set E:=
  {u | ∃ t∈Icc (0:ℝ) 1,∃ v∈EvalFacet a i,u=t•v}

/-- Equivalent inequality description of the genuine radial dual
cone. It also makes positive support and the zero case explicit. -/
def DomCone (a:I→E→ₗ[ℝ]ℝ)(i:I):Set E:=
  {u | 0≤a i u ∧ a i u≤1 ∧ ∀ j,a j u≤a i u}

lemma zero_dom (a:I→E→ₗ[ℝ]ℝ)(i:I):(0:E)∈DomCone a i:=by simp [DomCone]

lemma max_nonneg {a:I→E→ₗ[ℝ]ℝ}(good:GoodEval a){i:I}{u:E}
    (h:∀ j,a j u≤a i u):0≤a i u:=by
  by_cases hu:u=0
  · simp [hu]
  · obtain ⟨j,hj⟩:=good u hu
    exact hj.le.trans (h j)

theorem evalCone_eq_domCone {a:I→E→ₗ[ℝ]ℝ}(good:GoodEval a){i:I}(hf:(EvalFacet a i).Nonempty):
    EvalCone a i=DomCone a i:=by
  ext u
  constructor
  · rintro ⟨t,ht,v,⟨hv,hei⟩,rfl⟩
    change 0≤a i (t•v) ∧ a i (t•v)≤1 ∧ ∀ j,a j (t•v)≤a i (t•v)
    simp only [map_smul,smul_eq_mul,hei,mul_one]
    exact ⟨ht.1,ht.2,fun j=>by
      have H:=mul_le_mul_of_nonneg_left (hv j) ht.1
      simpa using H⟩
  · rintro ⟨h0,h1,hmax⟩
    by_cases hz:a i u=0
    · have hU:u=0:=by
        by_contra hn
        obtain ⟨j,hj⟩:=good u hn
        have hle:=hmax j
        rw [hz] at hle
        linarith
      obtain ⟨v,hv⟩:=hf
      exact ⟨0,⟨le_rfl,zero_le_one⟩,v,hv,by simp [hU]⟩
    · have hp:0<a i u:=lt_of_le_of_ne h0 (Ne.symm hz)
      refine ⟨a i u,⟨h0,h1⟩,(a i u)⁻¹•u,⟨?_,?_⟩,?_⟩
      · intro j
        rw [map_smul,smul_eq_mul]
        have H:=mul_le_mul_of_nonneg_left (hmax j) (inv_nonneg.mpr h0)
        simpa [hz] using H
      · simp [hz]
      · simp [smul_smul,hz]

end Generic

def sgn (j:Bool):ℝ:=if j then 1 else -1
lemma sgn_true:sgn true=1:=rfl
lemma sgn_false:sgn false= -1:=rfl
lemma sgn_not (j:Bool):sgn (!j)= -sgn j:=by cases j <;> norm_num [sgn]
lemma sgn_sq (j:Bool):sgn j*sgn j=1:=by cases j <;> norm_num [sgn]

def bj (t:ℝ)(j:Bool):ℝ:=1/(sgn j-t)

lemma bj_mul {t:ℝ}(ht:t∈Ioo (-1) 1)(j:Bool):(sgn j-t)*bj t j=1:=by
  have hn:sgn j-t≠0:=by cases j <;> simp [sgn] <;> linarith [ht.1,ht.2]
  unfold bj
  field_simp [hn]

lemma bj_ne_zero {t:ℝ}(ht:t∈Ioo (-1) 1)(j:Bool):bj t j≠0:=by
  intro hc
  have H:=bj_mul ht j
  rw [hc,mul_zero] at H
  norm_num at H

section Product
variable {E I:Type*} [AddCommGroup E] [Module ℝ E]

/-- Actual translated-vertex linear functional on the product with an
interval, where vertex sign j has coordinate ±1 and the interior
coordinate is t. -/
def prodEval (a:I→E→ₗ[ℝ]ℝ)(t:ℝ)(ij:I×Bool):(E×ℝ)→ₗ[ℝ]ℝ where
  toFun u:=a ij.1 u.1+(sgn ij.2-t)*u.2
  map_add' u v:=by simp;ring
  map_smul' r u:=by simp;ring

@[simp] lemma prodEval_apply (a:I→E→ₗ[ℝ]ℝ)(t:ℝ)(ij:I×Bool)(u:E×ℝ):
    prodEval a t ij u=a ij.1 u.1+(sgn ij.2-t)*u.2:=rfl

theorem good_prod (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)[Nonempty I]
    {t:ℝ}(ht:t∈Ioo (-1) 1):GoodEval (prodEval a t):=by
  rintro ⟨u,s⟩ hn
  by_cases hu:u=0
  · let i:I:=Classical.choice (inferInstance:Nonempty I)
    have hs:s≠0:=fun he=>hn (by simp [hu,he])
    by_cases hp:0≤s
    · refine ⟨(i,true),?_⟩
      simp [hu,sgn]
      exact mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hp hs.symm)
    · refine ⟨(i,false),?_⟩
      simp [hu,sgn]
      have hneg: -1-t<0:=by linarith [ht.1]
      exact mul_pos_of_neg_of_neg hneg (lt_of_not_ge hp)
  · obtain ⟨i,hi⟩:=good u hu
    by_cases hp:0≤s
    · refine ⟨(i,true),?_⟩
      simp [sgn]
      exact add_pos_of_pos_of_nonneg hi (mul_nonneg (by linarith [ht.2]) hp)
    · refine ⟨(i,false),?_⟩
      simp [sgn]
      exact add_pos_of_pos_of_nonneg hi (mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1]) (le_of_not_ge hp))

theorem prod_facet_nonempty (a:I→E→ₗ[ℝ]ℝ)(t:ℝ)(i:I)(j:Bool)
    (hf:(EvalFacet a i).Nonempty):(EvalFacet (prodEval a t) (i,j)).Nonempty:=by
  obtain ⟨u,hu,he⟩:=hf
  exact ⟨(u,0),by
    constructor
    · intro k;simpa using hu k.1
    · simpa using he⟩

/-- Pyramid over a base placed in E×{0}, with apex at (0,h).
This is an actual subset of the product space, not a formula for volume. -/
def pyramidOver (B:Set E)(h:ℝ):Set (E×ℝ):=
  {v | ∃ r∈Icc (0:ℝ) 1,∃ u∈B,v=(r•u,(1-r)*h)}

lemma sign_selected_nonneg {t s:ℝ}(ht:t∈Ioo (-1) 1)(j:Bool)
    (h:(sgn (!j)-t)*s≤(sgn j-t)*s):0≤(sgn j-t)*s:=by
  cases j
  · simp [sgn] at h ⊢
    have hs:s≤0:=by linarith
    have ht': -1-t≤0:=by linarith [ht.1]
    exact mul_nonneg_of_nonpos_of_nonpos ht' hs
  · simp [sgn] at h ⊢
    have hs:0≤s:=by linarith
    exact mul_nonneg (by linarith [ht.2]) hs

lemma sign_other_le {t:ℝ}(ht:t∈Ioo (-1) 1)(j k:Bool)(r:ℝ)(hr:r∈Icc 0 1):
    (sgn k-t)*((1-r)*bj t j)≤(sgn j-t)*((1-r)*bj t j):=by
  have H:=bj_mul ht j
  have he:(sgn j-t)*((1-r)*bj t j)=1-r:=by rw [mul_left_comm, H,mul_one]
  rw [he]
  by_cases hkj:k=j
  · subst k;exact he.le
  · cases j <;> cases k <;> simp_all [sgn,bj]
    · have hn: -1-t<0:=by linarith [ht.1]
      have hp:0<1-t:=by linarith [ht.2]
      have Hs:(1-r)*(-1-t)⁻¹≤0:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2) (inv_nonpos.mpr hn.le)
      exact (mul_nonpos_of_nonneg_of_nonpos hp.le Hs).trans (sub_nonneg.mpr hr.2)
    · have hp:0<1-t:=by linarith [ht.2]
      have hm: -1-t<0:=by linarith [ht.1]
      have Hs:0≤(1-r)*(1-t)⁻¹:=mul_nonneg (sub_nonneg.mpr hr.2) (inv_nonneg.mpr hp.le)
      exact (mul_nonpos_of_nonpos_of_nonneg hm.le Hs).trans (sub_nonneg.mpr hr.2)

/-- The key geometric product identity, valid for arbitrary t in the
open interval and every actual vertex: the product dual cone is
exactly the pyramid over its factor dual cone, with apex at the dual
interval endpoint. This proves the novel bridge, not assumes it. -/
theorem prod_dom_pyramid (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)
    {t:ℝ}(ht:t∈Ioo (-1) 1)(i:I)(j:Bool):
    DomCone (prodEval a t) (i,j)=pyramidOver (DomCone a i) (bj t j):=by
  ext v
  rcases v with ⟨u,s⟩
  constructor
  · rintro ⟨H0,H1,Hmax⟩
    simp only [prodEval_apply] at H0 H1 Hmax
    have hmax:∀ l,a l u≤a i u:=by
      intro l
      have H:=Hmax (l,j)
      simp only [Prod.fst,Prod.snd] at H
      linarith
    have hn:=max_nonneg good hmax
    have hsign:0≤(sgn j-t)*s:=by
      apply sign_selected_nonneg ht j
      have H:=Hmax (i,!j)
      simp only [Prod.fst,Prod.snd] at H
      linarith
    let r:ℝ:=1-(sgn j-t)*s
    have hr:r∈Icc 0 1:=⟨by dsimp [r];linarith,by dsimp [r];linarith⟩
    have hbound:a i u≤r:=by dsimp [r];linarith
    have hb: (1-r)*bj t j=s:=by
      dsimp [r]
      have hn:sgn j-t≠0:=by
        intro he;have H:=bj_mul ht j;rw [he,zero_mul] at H;norm_num at H
      unfold bj
      field_simp [hn]
      ring
    by_cases hr0:r=0
    · have hU:u=0:=by
        by_contra hU
        obtain ⟨l,hl⟩:=good u hU
        have hm:=hmax l
        rw [hr0] at hbound
        linarith
      exact ⟨r,hr,0,zero_dom a i,by simp [hU,hb]⟩
    · have hp:0<r:=lt_of_le_of_ne hr.1 (Ne.symm hr0)
      let x:E:=r⁻¹•u
      have hx:x∈DomCone a i:=by
        change 0≤a i (r⁻¹•u) ∧ a i (r⁻¹•u)≤1 ∧ ∀ l,a l (r⁻¹•u)≤a i (r⁻¹•u)
        simp only [map_smul,smul_eq_mul]
        refine ⟨mul_nonneg (inv_nonneg.mpr hp.le) hn,?_,?_⟩
        · have H:=mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hp.le)
          simpa [hr0] using H
        · intro l;exact mul_le_mul_of_nonneg_left (hmax l) (inv_nonneg.mpr hp.le)
      exact ⟨r,hr,x,hx,by simp [x,smul_smul,hr0,hb]⟩
  · rintro ⟨r,hr,x,⟨hx0,hx1,hxmax⟩,he⟩
    have hu:u=r•x:=(Prod.mk.inj he).1
    have hs:s=(1-r)*bj t j:=(Prod.mk.inj he).2
    have hp:(sgn j-t)*((1-r)*bj t j)=1-r:=by rw [mul_left_comm,bj_mul ht j,mul_one]
    change 0≤prodEval a t (i,j) (u,s) ∧ prodEval a t (i,j) (u,s)≤1 ∧
      ∀ l,prodEval a t l (u,s)≤prodEval a t (i,j) (u,s)
    simp only [prodEval_apply,Prod.fst,Prod.snd,hu,hs,map_smul,smul_eq_mul,hp]
    refine ⟨by nlinarith [mul_nonneg hr.1 hx0,hr.2],?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hx1 hr.1]
    · rintro ⟨l,k⟩
      simp only [Prod.fst,Prod.snd]
      exact add_le_add (mul_le_mul_of_nonneg_left (hxmax l) hr.1)
        ((sign_other_le ht j k r hr).trans_eq hp)

theorem prod_eval_pyramid (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)[Nonempty I]
    {t:ℝ}(ht:t∈Ioo (-1) 1)(i:I)(j:Bool)(hf:(EvalFacet a i).Nonempty):
    EvalCone (prodEval a t) (i,j)=pyramidOver (EvalCone a i) (bj t j):=by
  rw [evalCone_eq_domCone (good_prod a good ht) (prod_facet_nonempty a t i j hf),
    prod_dom_pyramid a good ht i j,evalCone_eq_domCone good hf]

end Product

#print axioms prod_dom_pyramid
#print axioms prod_eval_pyramid
end WinterW
