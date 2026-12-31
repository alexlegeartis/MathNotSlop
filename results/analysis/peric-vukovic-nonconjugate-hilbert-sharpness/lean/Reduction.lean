import ExpChange
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

abbrev Kernel := ℝ → ℝ → ℝ≥0∞

def Homogeneous (s : ℝ) (K : Kernel) : Prop :=
  ∀ c x y : ℝ, 0<c → 0<x → 0<y → K (c*x) (c*y) = powE c (-s) * K x y

noncomputable def moment (K : Kernel) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, K 1 z * powE z (-a) ∂posVol

noncomputable def h (K : Kernel) (l a : ℝ) (t : ℝ) : ℝ≥0∞ :=
  (K 1 (Real.exp t))^l * e ((l*(1-a))*t)

noncomputable def conv (k f : ℝ → ℝ≥0∞) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, k (v-u)*f u
noncomputable def tri (k f g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ u, k (v-u)*f u*g v
noncomputable def bilinear (K : Kernel) (l : ℝ) (f g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ x, (K x y)^l * f x * g y ∂posVol ∂posVol

theorem homogeneous_exp {K : Kernel} {s : ℝ} (hK : Homogeneous s K)
    (u v : ℝ) :
    K (Real.exp u) (Real.exp v) = e (-s*u) * K 1 (Real.exp (v-u)) := by
  have hh := hK (Real.exp u) 1 (Real.exp (v-u)) (Real.exp_pos _) (by norm_num) (Real.exp_pos _)
  have he : Real.exp u * Real.exp (v-u) = Real.exp v := by
    rw [← Real.exp_add,show u+(v-u)=v by ring]
  rw [mul_one,he,powE_exp] at hh
  exact hh

theorem h_meas (K : Kernel) {l a : ℝ} (hK : AEMeasurable (K 1) posVol) :
    AEMeasurable (h K l a) volume := by
  unfold h
  have hcomp := hK.comp_quasiMeasurePreserving exp_qmp
  exact (rpow_meas hcomp l).mul ((e_measurable.comp (measurable_const.mul measurable_id)).aemeasurable)

theorem moment_h_norm {K : Kernel} {l a : ℝ} (hl : 0<l) :
    lp volume l⁻¹ (h K l a) = (moment K a)^l := by
  have hl' : 0<l⁻¹ := by positivity
  unfold lp moment
  rw [inv_inv,exp_int]
  congr 1
  apply lintegral_congr
  intro t
  change ((K 1 (Real.exp t))^l * e ((l*(1-a))*t))^(l⁻¹) =
    e t * (K 1 (Real.exp t)*powE (Real.exp t) (-a))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hl'.le,← ENNReal.rpow_mul,
    mul_inv_cancel₀ hl.ne',ENNReal.rpow_one,e_rpow,powE_exp]
  calc
    _ = K 1 (Real.exp t) * e ((1-a)*t) := by
      congr 2
      calc
        l⁻¹*(l*(1-a)*t) = (l⁻¹*l)*((1-a)*t) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hl.ne',one_mul]
    _ = _ := by rw [show (1-a)*t=t+(-a)*t by ring,e_add]; ac_rfl

theorem bilinear_reduction {K : Kernel} {s l a b al : ℝ}
    (hK : Homogeneous s K) (hl : 0<l)
    (hab : a+b=2-s*l) (hb : 1-b=l*(1-al))
    (f g : ℝ → ℝ≥0∞) :
    bilinear K l f g = tri (h K l al) (T a f) (T b g) := by
  unfold bilinear tri
  rw [exp_int]
  apply lintegral_congr
  intro v
  rw [exp_int, ← lintegral_const_mul' _ _ (e_ne_top v)]
  apply lintegral_congr
  intro u
  rw [homogeneous_exp hK, ENNReal.mul_rpow_of_nonneg _ _ hl.le,e_rpow]
  unfold h T
  have he : v+u+l*(-s*u) = l*(1-al)*(v-u)+a*u+b*v := by
    rw [← hb]
    have hh : a+b=2-s*l := hab
    calc
      _ = v+u-s*l*u := by ring
      _ = (1-b)*(v-u)+a*u+b*v := by rw [show s*l=2-(a+b) by linarith]; ring
  calc
    _ = e (v+u+l*(-s*u)) * ((K 1 (Real.exp (v-u)))^l * f (Real.exp u) * g (Real.exp v)) := by
      rw [e_add,e_add]; ac_rfl
    _ = _ := by rw [he,e_add,e_add]; ac_rfl

-- Fixed parameters in the literal original inequality.
noncomputable def wX (q s A1 A2 : ℝ) := (1-s)*(conj q)⁻¹+A1-A2
noncomputable def wY (p s A1 A2 : ℝ) := (1-s)*(conj p)⁻¹+A2-A1

noncomputable def normX (p q s A1 A2 : ℝ) (f : ℝ → ℝ≥0∞) :=
  lp posVol p (fun x => powE x (wX q s A1 A2)*f x)
noncomputable def normY (p q s A1 A2 : ℝ) (g : ℝ → ℝ≥0∞) :=
  lp posVol q (fun y => powE y (wY p s A1 A2)*g y)

theorem normX_eq {p q s A1 A2 : ℝ} (hp : 0<p) (f : ℝ → ℝ≥0∞) :
    normX p q s A1 A2 f = lp volume p (T (ax p q s A1 A2) f) := by
  unfold normX wX
  rw [conj_inv, show (1-s)*(1-q⁻¹)+A1-A2 = ax p q s A1 A2-p⁻¹ by unfold ax; ring]
  exact lp_transform _ _ hp _

theorem normY_eq {p q s A1 A2 : ℝ} (hq : 0<q) (g : ℝ → ℝ≥0∞) :
    normY p q s A1 A2 g = lp volume q (T (ay p q s A1 A2) g) := by
  unfold normY wY
  rw [conj_inv, show (1-s)*(1-p⁻¹)+A2-A1 = ay p q s A1 A2-q⁻¹ by unfold ay; ring]
  exact lp_transform _ _ hq _

theorem original_reduction {K : Kernel} {p q s A1 A2 : ℝ}
    (hp : 1<p) (hq : 1<q) (hs : 1<p⁻¹+q⁻¹)
    (hrel : conj p*A1+conj q*A2=2-s) (hK : Homogeneous s K)
    (f g : ℝ → ℝ≥0∞) :
    bilinear K (lam p q) f g =
      tri (h K (lam p q) (alpha q A2)) (T (ax p q s A1 A2) f) (T (ay p q s A1 A2) g) :=
  bilinear_reduction hK (lam_range hp hq hs).1 (sum_a p q s A1 A2) (ay_relation hp hq hrel) f g

end PV
