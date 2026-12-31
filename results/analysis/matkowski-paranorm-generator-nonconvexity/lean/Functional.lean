import Scaling
noncomputable section
namespace Matk
open Set Filter

abbrev Vec := ℝ×ℝ
def NN (x : Vec) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2
def Energy (g : ℝ→ℝ) (w : ℝ) (x : Vec) := w*(g x.1+g x.2)
def P {g : ℝ→ℝ} (hg : Good g) (w : ℝ) (x : Vec) := invG hg (Energy g w x)

theorem NN_add {x y : Vec} (hx : NN x) (hy : NN y) : NN (x+y) :=
  ⟨add_nonneg hx.1 hy.1,add_nonneg hx.2 hy.2⟩
theorem Energy_nonneg {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0 ≤ w) {x : Vec} (hx : NN x) :
    0 ≤ Energy g w x := mul_nonneg hw (add_nonneg (hg.nonneg hx.1) (hg.nonneg hx.2))
theorem Energy_pos {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0<w) {x : Vec} (hx : NN x) (hx0 : x≠0) :
    0<Energy g w x := by
  apply mul_pos hw
  change 0<g x.1+g x.2
  by_cases h : 0<x.1
  · exact add_pos_of_pos_of_nonneg (hg.pos h) (hg.nonneg hx.2)
  · have h1 : x.1=0 := le_antisymm (le_of_not_gt h) hx.1
    have h2 : 0<x.2 := by
      by_contra hn
      have hh : x.2=0 := le_antisymm (le_of_not_gt hn) hx.2
      exact hx0 (Prod.ext h1 hh)
    exact add_pos_of_nonneg_of_pos (hg.nonneg hx.1) (hg.pos h2)
theorem P_nonneg {g : ℝ→ℝ} (hg : Good g) (w : ℝ) (x : Vec) : 0 ≤ P hg w x := inv_nonneg _ _
theorem P_zero {g : ℝ→ℝ} (hg : Good g) (w : ℝ) : P hg w 0=0 := by
  unfold P Energy; simp [hg.zero,inv_zero hg]
theorem g_P {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0 ≤ w) {x : Vec} (hx : NN x) :
    g (P hg w x)=Energy g w x := g_inv hg (Energy_nonneg hg hw hx)

theorem D_actual {g : ℝ→ℝ} (hg : Good g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D hg (g a) (g b)=g (a+b)-g a-g b := by unfold D; rw [inv_g hg ha,inv_g hg hb]

-- A scalar transformed-deficit inequality implies the actual triangle
-- inequality for every nonzero vector, with no restriction on coordinates.
def ScalarStrict {g : ℝ→ℝ} (hg : Good g) (w : ℝ) : Prop :=
  ∀ s1 t1 s2 t2 : ℝ, 0 ≤ s1 → 0 ≤ t1 → 0 ≤ s2 → 0 ≤ t2 →
    let S:=w*(s1+s2)
    let T:=w*(t1+t2)
    0<S → 0<T → w*(D hg s1 t1+D hg s2 t2)< D hg S T

theorem triangle_strict {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0<w) (hD : ScalarStrict hg w)
    {x y : Vec} (hx : NN x) (hy : NN y) (hx0 : x≠0) (hy0 : y≠0) :
    P hg w (x+y)<P hg w x+P hg w y := by
  let S:=Energy g w x
  let T:=Energy g w y
  have hS : 0<S := Energy_pos hg hw hx hx0
  have hT : 0<T := Energy_pos hg hw hy hy0
  have hh:=hD (g x.1) (g y.1) (g x.2) (g y.2)
    (hg.nonneg hx.1) (hg.nonneg hy.1) (hg.nonneg hx.2) (hg.nonneg hy.2) hS hT
  rw [D_actual hg hx.1 hy.1,D_actual hg hx.2 hy.2] at hh
  change w*( (g (x.1+y.1)-g x.1-g y.1) + (g (x.2+y.2)-g x.2-g y.2)) < D hg S T at hh
  have hcmp : Energy g w (x+y)<g (P hg w x+P hg w y) := by
    unfold D at hh
    change w*(g (x.1+y.1)+g (x.2+y.2))<g (invG hg S+invG hg T)
    unfold S T Energy at hh ⊢
    nlinarith
  apply (hg.lt_iff (P_nonneg hg _ _) (add_nonneg (P_nonneg hg _ _) (P_nonneg hg _ _))).1
  rw [g_P hg hw.le (NN_add hx hy)]
  exact hcmp

theorem triangle {g : ℝ→ℝ} (hg : Good g) {w : ℝ} (hw : 0<w) (hD : ScalarStrict hg w)
    {x y : Vec} (hx : NN x) (hy : NN y) : P hg w (x+y) ≤ P hg w x+P hg w y := by
  by_cases hx0 : x=0
  · subst x; rw [zero_add,P_zero hg,zero_add]
  · by_cases hy0 : y=0
    · subst y; rw [add_zero,P_zero hg,add_zero]
    · exact (triangle_strict hg hw hD hx hy hx0 hy0).le

theorem finite_scalar_strict (conc : BaseMidpointConcavity) : ScalarStrict f_good (1/4) := by
  intro s1 t1 s2 t2 hs1 ht1 hs2 ht2
  let S:=(1/4:ℝ)*(s1+s2)
  let T:=(1/4:ℝ)*(t1+t2)
  change 0<S → 0<T → (1/4:ℝ)*(Df s1 t1+Df s2 t2)<Df S T
  intro hS hT
  have hmid:=conc s1 t1 s2 t2 hs1 ht1 hs2 ht2
  have hSm : (s1+s2)/2=2*S := by unfold S; ring
  have hTm : (t1+t2)/2=2*T := by unfold T; ring
  rw [hSm,hTm] at hmid
  by_cases hlarge : 1/24 ≤ max S T
  · have h1:=(transformed_comparison hs1 ht1).2
    have h2:=(transformed_comparison hs2 ht2).2
    have h3:=(transformed_comparison hS.le hT.le).1
    have h4:=D0_scale_quant hS.le hT.le hlarge
    have h0:=D0_pos hS hT
    linarith
  · have hsmall : max S T<1/24 := lt_of_not_ge hlarge
    have hS0 : S<1/24 := (le_max_left S T).trans_lt hsmall
    have hT0 : T<1/24 := (le_max_right S T).trans_lt hsmall
    have hs1' : s1 ≤ 1/6 := by unfold S at hS0; linarith
    have hs2' : s2 ≤ 1/6 := by unfold S at hS0; linarith
    have ht1' : t1 ≤ 1/6 := by unfold T at hT0; linarith
    have ht2' : t2 ≤ 1/6 := by unfold T at hT0; linarith
    rw [small_unchanged hs1 ht1 hs1' ht1',small_unchanged hs2 ht2 hs2' ht2',
      small_unchanged hS.le hT.le (by linarith) (by linarith)]
    linarith [D0_scale_strict hS hT]

theorem finite_triangle (conc : BaseMidpointConcavity) {x y : Vec} (hx : NN x) (hy : NN y) :
    P f_good (1/4) (x+y) ≤ P f_good (1/4) x+P f_good (1/4) y :=
  triangle f_good (by norm_num) (finite_scalar_strict conc) hx hy
theorem finite_triangle_strict (conc : BaseMidpointConcavity) {x y : Vec}
    (hx : NN x) (hy : NN y) (hx0 : x≠0) (hy0 : y≠0) :
    P f_good (1/4) (x+y)<P f_good (1/4) x+P f_good (1/4) y :=
  triangle_strict f_good (by norm_num) (finite_scalar_strict conc) hx hy hx0 hy0

#print axioms Matk.triangle_strict
#print axioms Matk.finite_scalar_strict
#print axioms Matk.finite_triangle
#print axioms Matk.finite_triangle_strict
