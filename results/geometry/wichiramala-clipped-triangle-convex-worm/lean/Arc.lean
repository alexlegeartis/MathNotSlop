import Core
noncomputable section
open Set
namespace Wichiramala

def d : ℝ := 1108/2900
def xL : ℝ := 119/2900
def xR : ℝ := 989/2900
def ht : ℝ := 1008/2900
def slope : ℝ := 1008/119
lemma d_pos:0<d:=by norm_num [d]
lemma slope_pos:0<slope:=by norm_num [slope]
lemma xL_pos:0<xL:=by norm_num [xL]
lemma xLR:xL<xR:=by norm_num [xL,xR]
lemma xRd:xR<d:=by norm_num [xR,d]

def roof (x:ℝ):ℝ := min (slope*x) (min ht (slope*(d-x)))
def curve (x:ℝ):Pt := (x,roof x)
def ArcPt : Set Pt := curve '' Icc 0 d
def PolyArc : Set Pt := segment ℝ (v 0) (v 1) ∪ segment ℝ (v 1) (v 2) ∪ segment ℝ (v 2) (v 3)

lemma roof_left {x:ℝ} (hx:x≤xL):roof x=slope*x:=by
  unfold roof
  apply min_eq_left
  apply le_min
  · norm_num [slope,ht,xL] at *; linarith
  · norm_num [slope,d,xL] at *; linarith

lemma roof_middle {x:ℝ} (hl:xL≤x) (hr:x≤xR):roof x=ht:=by
  unfold roof
  rw [min_eq_left (show ht≤slope*(d-x) by norm_num [ht,slope,d,xR] at *; linarith)]
  exact min_eq_right (by norm_num [ht,slope,xL] at *; linarith)

lemma roof_right {x:ℝ} (hx:xR≤x):roof x=slope*(d-x):=by
  unfold roof
  rw [min_eq_right (show slope*(d-x)≤ht by norm_num [ht,slope,d,xR] at *; linarith)]
  exact min_eq_right (by norm_num [slope,d,xR] at *; linarith)

lemma curve_left {x:ℝ} (hx:x≤xL):curve x=(x,slope*x+0):=by simp [curve,roof_left hx]
lemma curve_middle {x:ℝ} (hl:xL≤x) (hr:x≤xR):curve x=(x,0*x+ht):=by simp [curve,roof_middle hl hr]
lemma curve_right {x:ℝ} (hx:xR≤x):curve x=(x,(-slope)*x+slope*d):=by
  rw [curve,roof_right hx]; apply Prod.ext <;> simp <;> ring

lemma curve_v0 : curve 0=v 0:=by
  rw [curve_left xL_pos.le]; norm_num [v,Fin.ext_iff]
lemma curve_v1 : curve xL=v 1:=by
  rw [curve_left le_rfl]; norm_num [v,Fin.ext_iff,slope,xL]
lemma curve_v2 : curve xR=v 2:=by
  rw [curve_middle xLR.le le_rfl]; norm_num [v,Fin.ext_iff,xR,ht]
lemma curve_v3 : curve d=v 3:=by
  rw [curve_right xRd.le]; norm_num [v,Fin.ext_iff,d,slope]

lemma curve_cont : Continuous curve:=by
  unfold curve roof
  exact continuous_id.prodMk ((continuous_const.mul continuous_id).min (continuous_const.min
    (continuous_const.mul (continuous_const.sub continuous_id))))
lemma curve_inj : Function.Injective curve:=fun x y h=>congrArg Prod.fst h

-- A graph affine on an interval is exactly the corresponding closed segment.
lemma graph_segment {l r A B:ℝ} (hlr:l<r)
    (h:∀ x∈Icc l r,curve x=(x,A*x+B)):
    curve '' Icc l r = segment ℝ (curve l) (curve r):=by
  have Hleft:=h l ⟨le_rfl,hlr.le⟩
  have Hright:=h r ⟨hlr.le,le_rfl⟩
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩
    let lam:= (x-l)/(r-l)
    have hden:0<r-l:=sub_pos.mpr hlr
    have hlam0:0≤lam:=div_nonneg (sub_nonneg.mpr hx.1) hden.le
    have hlam1:lam≤1:=(div_le_one hden).mpr (by linarith [hx.2])
    refine ⟨1-lam,lam,by linarith,hlam0,by ring,?_⟩
    rw [Hleft,Hright,h x hx]
    have Hlam:lam*(r-l)=x-l:=div_mul_cancel₀ _ hden.ne'
    apply Prod.ext
    · change (1-lam)*l+lam*r=x
      linarith
    · change (1-lam)*(A*l+B)+lam*(A*r+B)=A*x+B
      have hh:=congrArg (fun z:ℝ=>A*z) Hlam
      linarith [hh]
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    let x:=s*l+t*r
    have h1:l≤x:=by
      unfold x
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hlr.le),congrArg (fun z:ℝ=>l*z) hst]
    have h2:x≤r:=by
      unfold x
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hlr.le),congrArg (fun z:ℝ=>r*z) hst]
    refine ⟨x,⟨h1,h2⟩,?_⟩
    rw [h x ⟨h1,h2⟩,Hleft,Hright]
    apply Prod.ext
    · rfl
    · change A*x+B=s*(A*l+B)+t*(A*r+B)
      unfold x
      nlinarith [congrArg (fun z:ℝ=>B*z) hst]

theorem arc_polyline : ArcPt=PolyArc:=by
  have H1:curve '' Icc 0 xL=segment ℝ (v 0) (v 1):=by
    rw [←curve_v0,←curve_v1]
    exact graph_segment xL_pos (fun x hx=>curve_left hx.2)
  have H2:curve '' Icc xL xR=segment ℝ (v 1) (v 2):=by
    rw [←curve_v1,←curve_v2]
    exact graph_segment xLR (fun x hx=>curve_middle hx.1 hx.2)
  have H3:curve '' Icc xR d=segment ℝ (v 2) (v 3):=by
    rw [←curve_v2,←curve_v3]
    exact graph_segment xRd (fun x hx=>curve_right hx.1)
  unfold ArcPt PolyArc
  rw [←H1,←H2,←H3,←image_union,←image_union,
      Icc_union_Icc_eq_Icc xL_pos.le xLR.le,
      Icc_union_Icc_eq_Icc ((xL_pos.trans xLR).le) xRd.le]

lemma vertex_mem (i:Fin 4):v i∈ArcPt:=by
  fin_cases i
  · exact ⟨0,⟨le_rfl,d_pos.le⟩,curve_v0⟩
  · exact ⟨xL,⟨xL_pos.le,(xLR.trans xRd).le⟩,curve_v1⟩
  · exact ⟨xR,⟨(xL_pos.trans xLR).le,xRd.le⟩,curve_v2⟩
  · exact ⟨d,⟨d_pos.le,le_rfl⟩,curve_v3⟩

-- The closed convex trapezoid under the roof.
def Trap : Set Pt := {z|0≤z.2 ∧ z.2≤slope*z.1 ∧ z.2≤ht ∧ z.2≤slope*(d-z.1)}

lemma trap_convex : Convex ℝ Trap:=by
  intro x hx y hy s t hs htn hst
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  change 0≤s*x.2+t*y.2 ∧ s*x.2+t*y.2≤slope*(s*x.1+t*y.1) ∧
    s*x.2+t*y.2≤ht ∧ s*x.2+t*y.2≤slope*(d-(s*x.1+t*y.1))
  have H0:=add_nonneg (mul_nonneg hs hx0) (mul_nonneg htn hy0)
  have H1:=add_le_add (mul_le_mul_of_nonneg_left hx1 hs) (mul_le_mul_of_nonneg_left hy1 htn)
  have H2:=add_le_add (mul_le_mul_of_nonneg_left hx2 hs) (mul_le_mul_of_nonneg_left hy2 htn)
  have H3:=add_le_add (mul_le_mul_of_nonneg_left hx3 hs) (mul_le_mul_of_nonneg_left hy3 htn)
  exact ⟨H0,by nlinarith only [H1],by nlinarith only [H2,congrArg (fun z:ℝ=>ht*z) hst],
    by nlinarith only [H3,congrArg (fun z:ℝ=>slope*d*z) hst]⟩

lemma curve_trap {x:ℝ} (hx:x∈Icc 0 d):curve x∈Trap:=by
  have H0:0≤slope*x:=mul_nonneg slope_pos.le hx.1
  have H1:0≤ht:=by norm_num [ht]
  have H2:0≤slope*(d-x):=mul_nonneg slope_pos.le (sub_nonneg.mpr hx.2)
  change 0≤roof x ∧ roof x≤slope*x ∧ roof x≤ht ∧ roof x≤slope*(d-x)
  unfold roof
  exact ⟨le_min H0 (le_min H1 H2),min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

lemma arc_on_boundary : ArcPt⊆frontier Trap:=by
  rintro z ⟨x,hx,rfl⟩
  change curve x∈closure Trap\interior Trap
  refine ⟨subset_closure (curve_trap hx),?_⟩
  intro H
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior (curve x) H
  let z':Pt:=(x,roof x+ε/2)
  have hb:z'∈Metric.ball (curve x) ε:=by
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist x x) (dist (roof x+ε/2) (roof x))<ε
    simp only [dist_self,Real.dist_eq]
    rw [show roof x+ε/2-roof x=ε/2 by ring,abs_of_pos (by positivity)]
    exact max_lt hε (by linarith)
  have hz':z'∈Trap:=interior_subset (hball hb)
  have hroof:roof x+ε/2≤roof x:=by
    rcases hz' with ⟨_,h1,h2,h3⟩
    exact le_min h1 (le_min h2 h3)
  linarith

end Wichiramala
