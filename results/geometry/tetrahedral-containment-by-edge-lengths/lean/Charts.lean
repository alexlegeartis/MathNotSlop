module
public import Euler
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

def chartSign (b : Bool) : ℝ := if b then -1 else 1
theorem chartSign_sq (b : Bool) : chartSign b^2=1 := by cases b <;> norm_num [chartSign]
noncomputable def chartC (b : Bool) (x : ℝ) : ℝ := chartSign b*ratC x
noncomputable def chartS (b : Bool) (x : ℝ) : ℝ := chartSign b*ratS x
theorem chart_circle (b : Bool) (x : ℝ) : chartC b x^2+chartS b x^2=1 := by
  unfold chartC chartS
  rw [mul_pow,mul_pow,chartSign_sq,one_mul,one_mul]
  exact rat_circle x

theorem positive_half_chart {c s : ℝ} (h : c^2+s^2=1) (hc : 0≤c) :
    ∃ t : ℝ, -1≤t ∧ t≤1 ∧ ratC t=c ∧ ratS t=s := by
  have ha : 0<1+c := by linarith
  let t := s/(1+c)
  have hlo : -(1+c)≤s := by nlinarith [sq_nonneg c]
  have hhi : s≤1+c := by nlinarith [sq_nonneg c]
  have ht : t*(1+c)=s := div_mul_cancel₀ _ (ne_of_gt ha)
  have hsq : t^2*(1+c)=1-c := by
    apply mul_right_cancel₀ (ne_of_gt ha)
    calc
      _ = (t*(1+c))^2 := by ring
      _ = s^2 := by rw [ht]
      _ = (1-c)*(1+c) := by nlinarith
  refine ⟨t,?_,?_,?_,?_⟩
  · exact (le_div_iff₀ ha).mpr (by linarith)
  · exact (div_le_iff₀ ha).mpr (by linarith)
  · unfold ratC
    apply (div_eq_iff (ne_of_gt (rat_denom_pos t))).mpr
    nlinarith
  · unfold ratS
    apply (div_eq_iff (ne_of_gt (rat_denom_pos t))).mpr
    calc
      2*t=t*((1+c)+t^2*(1+c)) := by rw [hsq]; ring
      _ = (t*(1+c))*(1+t^2) := by ring
      _ = _ := by rw [ht]

/-- Both closed semicircle charts cover the entire unit circle, including
the two seam points and the point (-1,0). -/
theorem chart_cover {c s : ℝ} (h : c^2+s^2=1) :
    ∃ (b : Bool) (x : ℝ), -1≤x ∧ x≤1 ∧ chartC b x=c ∧ chartS b x=s := by
  by_cases hc : 0≤c
  · obtain ⟨t,htl,hth,hC,hS⟩ := positive_half_chart h hc
    exact ⟨false,t,htl,hth,by simpa [chartC,chartSign] using hC,by simpa [chartS,chartSign] using hS⟩
  · obtain ⟨t,htl,hth,hC,hS⟩ := positive_half_chart (c:= -c) (s:= -s) (by nlinarith) (by linarith)
    exact ⟨true,t,htl,hth,by simp [chartC,chartSign,hC],by simp [chartS,chartSign,hS]⟩

noncomputable def chartRot (u e : V) (b d : Bool) (x y : ℝ) : M :=
  euler u e (chartC b x) (chartS b x) (chartC d y) (chartS d y)

theorem chartRot_proper {u e : V} (hu : u≠0) (he : e≠0) (b d : Bool) (x y : ℝ) :
    Proper (chartRot u e b d x y) :=
  euler_proper hu he (chart_circle b x) (chart_circle d y)

theorem chartRot_contact {u e : V} (hu : u≠0) (he : e≠0) (b d : Bool) (x y : ℝ) :
    dot u (chartRot u e b d x y *ᵥ e)=0 := euler_contact hu he _ _ _ _

theorem proper_fit_charts (P Q : Tet) :
    (∃ (R : M),Proper R ∧ ∃ t,setFit P Q R t) ↔
      ∃ (i j k : Fin 4) (b d : Bool) (x y : ℝ),
        j≠k ∧ -1≤x ∧ x≤1 ∧ -1≤y ∧ y≤1 ∧
        energy P Q (chartRot (P.normal i) (Q.vertex j-Q.vertex k) b d x y)≤1 := by
  constructor
  · intro h
    obtain ⟨R,i,j,k,hR,hjk,hc,hE⟩ := (proper_fit_contact P Q).mp h
    have hu := normal_ne P i
    have he := sub_ne_zero.mpr (fun hh=>hjk (vertex_inj Q hh))
    obtain ⟨c,s,a,b,hcs,hab,heq⟩ := contact_euler hu he hR hc
    obtain ⟨β,x,hxl,hxh,hcx,hsx⟩ := chart_cover hcs
    obtain ⟨δ,y,hyl,hyh,hay,hby⟩ := chart_cover hab
    refine ⟨i,j,k,β,δ,x,y,hjk,hxl,hxh,hyl,hyh,?_⟩
    unfold chartRot
    rw [hcx,hsx,hay,hby,←heq]
    exact hE
  · rintro ⟨i,j,k,b,d,x,y,hjk,hxl,hxh,hyl,hyh,hE⟩
    let R := chartRot (P.normal i) (Q.vertex j-Q.vertex k) b d x y
    have he := sub_ne_zero.mpr (fun hh=>hjk (vertex_inj Q hh))
    exact ⟨R,chartRot_proper (normal_ne P i) he b d x y,(eliminate_translation P Q R).mpr hE⟩

#print axioms TetraGeom.chart_cover
#print axioms TetraGeom.proper_fit_charts
end TetraGeom
