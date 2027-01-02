import SecondLimit
import Sign
import Mathlib.Tactic.Module
namespace Langi
open Filter Set Topology
namespace Data
variable (D : Data)
lemma sign_v {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0)
    {a b : ℝ} (hb : 0<b) : 0<dot (D.g (a•u+b•v)) v := by
  rw [add_comm]; exact D.sign_u hv hu h' h hb
lemma ha_pos {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) {lmb : ℝ} (hl : 0<lmb) :
    0<dot (D.g (D.ha u (lmb•v))) u ∧ 0<dot (D.g (D.ha u (lmb•v))) v := by
  have hi := D.scaled_leg_inside hu hv h h' hl
  rw [D.ha_repr,smul_smul]
  exact ⟨D.sign_u hu hv h h' (sub_pos.mpr hi.2),D.sign_v hu hv h h' (mul_pos hi.1 hl)⟩
lemma interior_ratio {u v : V} (H : D.Billiard) (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ lmb : ℝ, 0<lmb →
      dot (D.g ((q*lmb)•u+(-(1-q))•v)) u=dot (D.g (D.ha u (lmb•v))) u ∧
      dot (D.g ((q*lmb)•u+(-(1-q))•v)) v= -dot (D.g (D.ha u (lmb•v))) v := by
  obtain ⟨q,hq,hl⟩ := D.second_limit H hu hv h h'
  have H1 := hl 1 (by norm_num)
  have hp := D.ha_pos hu hv h h' (show (0:ℝ)<1 by norm_num)
  simp only [one_smul] at hp
  have q0 : q≠0 := by
    intro he
    rw [he] at H1
    norm_num [D.g_neg,neg_dot,h'] at H1
    linarith [hp.1,H1.1]
  have q1 : q≠1 := by
    intro he
    rw [he] at H1
    norm_num [h] at H1
    linarith [hp.2]
  exact ⟨q,⟨lt_of_le_of_ne hq.1 q0.symm,lt_of_le_of_ne hq.2 q1⟩,hl⟩
lemma refl_support_pos {u v : V} (H : D.Billiard) (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0)
    {a b : ℝ} (ha : 0<a) (hb : b≠0) :
    ∃ y : V, dot (D.g y) u=dot (D.g (a•u+b•v)) u ∧
      dot (D.g y) v= -dot (D.g (a•u+b•v)) v := by
  obtain ⟨q,hq,hl⟩ := D.interior_ratio H hu hv h h'
  let x : V := a•u+b•v
  have hxn : x≠0 := D.combo_ne hu hv h h' (Or.inl ha.ne')
  rcases lt_or_gt_of_ne hb with hbn|hbp
  · let lmb := a*(1-q)/((-b)*q)
    have hlmb : 0<lmb := div_pos (mul_pos ha (sub_pos.mpr hq.2)) (mul_pos (neg_pos.mpr hbn) hq.1)
    have E := hl lmb hlmb
    have Hx : x=((-b)/(1-q))•((q*lmb)•u+(-(1-q))•v) := by
      unfold x
      rw [smul_add,smul_smul,smul_smul]
      have h1 : (-b)/(1-q)*(q*lmb)=a := by unfold lmb; field_simp [hq.1.ne',(sub_ne_zero.mpr hq.2.ne'),hbn.ne'] <;> ring
      have h2 : (-b)/(1-q)*(-(1-q))=b := by field_simp [(sub_ne_zero.mpr hq.2.ne')] <;> ring
      rw [h1,h2]
    have Hg : D.g x = D.g ((q*lmb)•u+(-(1-q))•v) := by rw [Hx,D.g_smul (div_pos (neg_pos.mpr hbn) (sub_pos.mpr hq.2))]
    refine ⟨D.ha u (lmb•v),?_,?_⟩
    change dot (D.g (D.ha u (lmb•v))) u=dot (D.g x) u
    rw [Hg]; exact E.1.symm
    change dot (D.g (D.ha u (lmb•v))) v= -dot (D.g x) v
    rw [Hg,E.2,neg_neg]
  · have U : 0<dot (D.g x) u := D.sign_u hu hv h h' ha
    have W : 0<dot (D.g x) v := D.sign_v hu hv h h' hbp
    let lmb := dot (D.g x) u / dot (D.g x) v
    have hlmb : 0<lmb := div_pos U W
    have hd : lmb•v-u≠0 := by
      intro he
      have hh := congrArg (dot (D.g u)) (sub_eq_zero.mp he)
      simp [dot_smul,h,D.self,hu] at hh
    have hxort : dot (D.g x) (lmb•v-u)=0 := by rw [dot_sub,dot_smul]; unfold lmb; field_simp; ring
    obtain ⟨r,hr⟩ := D.orth_ray hxn hd hxort (D.ha_orth hd)
    have hi := D.scaled_leg_inside hu hv h h' hlmb
    have E : 1-D.ba u (lmb•v) = r*a := by
      have hh := congrArg (dot (D.g u)) hr
      rw [D.ha_repr,dot_add,dot_smul,dot_smul,dot_smul,D.self,hu,h,mul_one,mul_zero,mul_zero,add_zero, dot_smul] at hh
      unfold x at hh
      simpa [dot_add,dot_smul,D.self,hu,h] using hh
    have hrp : 0<r := by
      by_contra! hn
      have Hn := mul_nonpos_of_nonpos_of_nonneg hn ha.le
      linarith [hi.2]
    have G : D.g (D.ha u (lmb•v))=D.g x := by rw [hr,D.g_smul hrp]
    have E' := hl lmb hlmb
    exact ⟨(q*lmb)•u+(-(1-q))•v,by rw [←G]; exact E'.1,by rw [←G]; exact E'.2⟩
lemma pos_refl_le {u v : V} (H : D.Billiard) (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) {a b : ℝ} (ha : 0<a) :
    D.F (a•u+b•v) ≤ D.F (a•u+(-b)•v) := by
  by_cases hb : b=0
  · simp [hb]
  obtain ⟨y,hy,hz⟩ := D.refl_support_pos H hu hv h h' ha hb
  have T := D.le y (a•u+(-b)•v)
  calc
    D.F (a•u+b•v) = dot (D.g (a•u+b•v)) (a•u+b•v) := (D.self _).symm
    _ = dot (D.g y) (a•u+(-b)•v) := by rw [dot_add,dot_smul,dot_smul,dot_add,dot_smul,dot_smul,hy,hz]; ring
    _ ≤ _ := T
lemma refl_eq {u v : V} (H : D.Billiard) (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) (a b : ℝ) :
    D.F (a•u+(-b)•v) = D.F (a•u+b•v) := by
  have he {a b : ℝ} (ha : 0<a) : D.F (a•u+(-b)•v)=D.F (a•u+b•v) :=
    le_antisymm (by simpa only [neg_neg] using D.pos_refl_le H hu hv h h' (b:= -b) ha)
      (D.pos_refl_le H hu hv h h' (b:=b) ha)
  rcases lt_trichotomy a 0 with hn|hz|hp
  · have z := he (b:=b) (neg_pos.mpr hn)
    have E1 : (-a)•u+(-b)•v= -(a•u+b•v) := by module
    have E2 : (-a)•u+b•v= -(a•u+(-b)•v) := by module
    rw [E1,E2,D.neg,D.neg] at z
    exact z.symm
  · simp [hz,D.neg,D.smul]
  · exact he hp
lemma orth_coords {u v : V} (hu : D.F u=1) (hv : D.F v=1)
    (h : dot (D.g u) v=0) (h' : dot (D.g v) u=0) (x : V) :
    x=dot (D.g u) x•u+dot (D.g v) x•v := by
  have nd := D.indep hu (D.unit_ne hv) h
  have E := decompose nd x
  have H1 := congrArg (dot (D.g u)) E
  have H2 := congrArg (dot (D.g v)) E
  simp only [dot_add,dot_smul,D.self,hu,hv,h,h',mul_one,mul_zero,add_zero,zero_add] at H1 H2
  rw [H1,H2]; exact E
noncomputable def axisFlip (v : V) : V →ₗ[ℝ] V where
  toFun x := x-(2*dot (D.g v) x)•v
  map_add' x y := by change x+y-(2*dot (D.g v) (x+y))•v = (x-(2*dot (D.g v) x)•v)+(y-(2*dot (D.g v) y)•v); rw [dot_add]; module
  map_smul' r x := by change r•x-(2*dot (D.g v) (r•x))•v = r•(x-(2*dot (D.g v) x)•v); rw [dot_smul]; module
lemma flip_combo {u v : V} (hv : D.F v=1) (h' : dot (D.g v) u=0) (a b : ℝ) :
    D.axisFlip v (a•u+b•v)=a•u+(-b)•v := by
  change a•u+b•v-(2*dot (D.g v) (a•u+b•v))•v=_
  rw [dot_add,dot_smul,dot_smul,D.self,hv,h',mul_zero,mul_one,zero_add]
  module
lemma reflections (H : D.Billiard) (v0 : V) (hn : v0≠0) :
    ∃ R : V →ₗ[ℝ] V, Function.Involutive R ∧
      (∀ z, D.F (R z)=D.F z) ∧ R v0=-v0 ∧ ∀ z, ∃ s : ℝ, R z-z=s•v0 := by
  let v := (D.F v0)⁻¹•v0
  have hv := D.normalized hn
  have nv := D.unit_ne hv
  let u := D.normal v
  have hu := D.normal_unit nv
  have h := D.normal_orth nv
  have h' := D.sym_orth_unit H hu hv h
  refine ⟨D.axisFlip v,?_,?_,?_,?_⟩
  · intro z
    let a := dot (D.g u) z
    let b := dot (D.g v) z
    have E : z=a•u+b•v := D.orth_coords hu hv h h' z
    rw [E,D.flip_combo hv h',D.flip_combo hv h',neg_neg]
  · intro z
    have E := D.orth_coords hu hv h h' z
    nth_rw 1 [E]
    rw [D.flip_combo hv h']
    exact (D.refl_eq H hu hv h h' _ _).trans (congrArg D.F E).symm
  · have ev : v0=D.F v0•v := by unfold v; rw [smul_smul,mul_inv_cancel₀ (D.pos v0 hn).ne',one_smul]
    nth_rw 1 [ev]
    rw [map_smul]
    have flip : D.axisFlip v v=-v := by
      simpa only [zero_smul,zero_add,one_smul,neg_one_smul] using D.flip_combo (u:=u) (v:=v) hv h' 0 1
    rw [flip,smul_neg,←ev]
  · intro z
    refine ⟨-(2*dot (D.g v) z)*(D.F v0)⁻¹,?_⟩
    change z-(2*dot (D.g v) z)•v-z=_
    unfold v
    module
end Data
end Langi
