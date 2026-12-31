import Fourier
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p]

def posPart (t : ℝ) : ℝ := max t 0

def fourierL1 (t : ZMod p→ℝ) : ℝ := ∑ z,‖hat t z‖

theorem fourierL1_nonneg (t : ZMod p→ℝ) : 0≤fourierL1 t := sum_nonneg fun _ _=>norm_nonneg _

theorem avg_pair_upper (u t : ZMod p→ℝ) (ht : avg t=0) (δ : ℝ) (hδ : 0≤δ)
    (hu : ∀ z ≠ 0,‖hat u z‖≤δ) : avg (fun x=>u x*t x)≤δ*fourierL1 t := by
  have H : ‖(avg (fun x=>u x*t x):ℂ)‖≤∑ z:ZMod p,‖hat u z*hat t (-z)‖ := by
    rw [pairing]; exact norm_sum_le _ _
  rw [Complex.norm_real,Real.norm_eq_abs] at H
  apply (le_abs_self _).trans
  apply H.trans
  calc
    _ ≤ ∑ z:ZMod p, δ*‖hat t (-z)‖ := by
      apply sum_le_sum
      intro z hz
      by_cases h : z=0
      · simp [h,hat_zero,ht]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hu z h) (norm_nonneg _)
    _ = δ*fourierL1 t := by
      rw [←mul_sum]
      unfold fourierL1
      congr 1
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun x=>rfl)

/-- The separator must have exactly zero mean. The conclusion imposes no
condition at the zero Fourier coefficient of the dominated partner. -/
theorem separate_nonzero (u t : ZMod p→ℝ) (ht : avg t=0) {a B : ℝ}
    (ha : 0<a) (hB : 0<B) (hL1 : fourierL1 t≤B)
    (hpair : a≤avg (fun x=>u x*t x)) : ∃ z≠0, a/(2*B)≤‖hat u z‖ := by
  by_contra! hno
  have H:=avg_pair_upper u t ht (a/(2*B)) (div_nonneg ha.le (by positivity))
    (fun z hz=>(hno z hz).le)
  have H' := mul_le_mul_of_nonneg_left hL1 (div_nonneg ha.le (by positivity : 0≤2*B))
  have E : a/(2*B)*B=a/2 := by field_simp [hB.ne']
  rw [E] at H'
  linarith

def majorF (P : ZMod p→ℝ) (x : ZMod p) := (1+P x)/2

def majorG (P : ZMod p→ℝ) (x : ZMod p) := (1-P x)/2

def subH (P T : ZMod p→ℝ) (x : ZMod p) := if 0<T x then majorF P x else 0

theorem major_bounds {P : ZMod p→ℝ} (hP : ∀ x,|P x|≤1) :
    (∀ x,0≤majorF P x ∧ majorF P x≤1) ∧ (∀ x,0≤majorG P x ∧ majorG P x≤1) := by
  constructor <;> intro x <;> have H:=abs_le.mp (hP x) <;> simp only [majorF,majorG] <;> constructor <;> linarith

theorem h_bounds {P T : ZMod p→ℝ} (hP : ∀ x,|P x|≤1) :
  ∀ x,0≤subH P T x ∧ subH P T x≤majorF P x := by
  intro x
  have H:=(major_bounds hP).1 x
  unfold subH
  split_ifs
  · exact ⟨H.1,le_rfl⟩
  · exact ⟨le_rfl,H.1⟩

theorem major_means {P : ZMod p→ℝ} (hmean : avg P=0) :
  avg (majorF P)=1/2 ∧ avg (majorG P)=1/2 := by
  unfold majorF majorG
  constructor
  · simp_rw [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,avg_mul,avg_add,avg_const,hmean]; norm_num
  · simp_rw [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,avg_mul,avg_sub,avg_const,hmean]; norm_num

theorem major_difference (P : ZMod p→ℝ) (x : ZMod p) : majorF P x-majorG P x=P x := by
  unfold majorF majorG; ring

theorem h_mul (P T : ZMod p→ℝ) (x : ZMod p) : subH P T x*T x=majorF P x*posPart (T x) := by
  by_cases hx : 0<T x
  · simp [subH,hx,posPart,max_eq_left hx.le]
  · simp [subH,hx,posPart,max_eq_right (not_lt.mp hx)]

theorem partner_inequality {P T h0 : ZMod p→ℝ} (h0p : ∀ x,0≤h0 x ∧ h0 x≤majorG P x) :
  ∀ x, P x*posPart (T x)≤(subH P T x-h0 x)*T x := by
  intro x
  rw [sub_mul,h_mul]
  have H : h0 x*T x≤majorG P x*posPart (T x) := by
    by_cases Hx : 0≤T x
    · rw [posPart,max_eq_left Hx]; exact mul_le_mul_of_nonneg_right (h0p x).2 Hx
    · rw [posPart,max_eq_right (not_le.mp Hx).le,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (h0p x).1 (not_le.mp Hx).le
  rw [←major_difference P x,sub_mul]
  linarith

/-- Use a fixed raw mask R for the subfunction and a smoothed test T.
The error is paid once, since h and every partner lie in [0,1]. -/
theorem smoothed_pair_lower {P R T h0 : ZMod p→ℝ} (hP : ∀ x,|P x|≤1)
    (h0p : ∀ x,0≤h0 x ∧ h0 x≤majorG P x) :
  avg (fun x=>P x*posPart (R x))-avg (fun x=>|T x-R x|)≤
    avg (fun x=>(subH P R x-h0 x)*T x) := by
  rw [←avg_sub]
  apply avg_mono
  intro x
  have Hp:=partner_inequality (T:=R) h0p x
  have Hh:=h_bounds (T:=R) hP x
  have Hh1:=Hh.2.trans ((major_bounds hP).1 x).2
  have H01:=(h0p x).2.trans ((major_bounds hP).2 x).2
  have Hd : |subH P R x-h0 x|≤1:=abs_le.mpr ⟨by linarith [Hh.1,H01],by linarith [Hh1,(h0p x).1]⟩
  have Herr : -|T x-R x|≤(subH P R x-h0 x)*(T x-R x) := by
    have H := mul_le_mul_of_nonneg_right Hd (abs_nonneg (T x-R x))
    rw [←abs_mul,one_mul] at H
    exact (neg_le_neg H).trans (neg_abs_le _)
  linarith

/-- The actual target witnesses, with a fixed raw-mask mass and an explicit
small L1 deviation of the zero-mean Fourier test. -/
theorem assemble_mask {P R T : ZMod p→ℝ} (hP : ∀ x,|P x|≤1) (hmeanP : avg P=0) (hmeanT : avg T=0)
    {α a B : ℝ} (ha : 0<a) (hB : 0<B)
    (hclose : ∀ z,‖hat P z‖<α)
    (hcorr : a≤avg (fun x=>P x*posPart (R x))-avg (fun x=>|T x-R x|))
    (hL1 : fourierL1 T≤B) (hmass : 1/100≤avg (subH P R)) :
    ∃ f g h : ZMod p→ℝ,
      (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
      avg f=1/2 ∧ avg g=1/2 ∧ (∀ z,‖hat f z-hat g z‖<α) ∧
      (∀ x,0≤h x ∧ h x≤f x) ∧ 1/100≤avg h ∧
      ∀ h0 : ZMod p→ℝ,(∀ x,0≤h0 x ∧ h0 x≤g x)→∃ z≠0, a/(2*B)≤‖hat h z-hat h0 z‖ := by
  refine ⟨majorF P,majorG P,subH P R,(major_bounds hP).1,(major_bounds hP).2,
    (major_means hmeanP).1,(major_means hmeanP).2,?_,h_bounds hP,hmass,?_⟩
  · intro z
    rw [←hat_sub]
    simp_rw [major_difference]
    exact hclose z
  · intro h0 hh0
    have H:=smoothed_pair_lower (R:=R) (T:=T) hP hh0
    obtain ⟨z,hz,hbound⟩:=separate_nonzero (fun x=>subH P R x-h0 x) T hmeanT ha hB hL1 (hcorr.trans H)
    rw [hat_sub] at hbound
    exact ⟨z,hz,hbound⟩

end
end CrootLev
