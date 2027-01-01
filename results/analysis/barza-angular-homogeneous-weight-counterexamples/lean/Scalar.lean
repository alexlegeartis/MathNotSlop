import Base
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma lineMass_const (c a b:ℝ) : lineMass (fun _=>c) (Ioo a b)=ENNReal.ofReal c*ENNReal.ofReal (b-a) := by
  unfold lineMass; rw [setLIntegral_const,Real.volume_Ioo]
lemma lineMass_mono {f g:ℝ→ℝ} {S:Set ℝ} (hS:MeasurableSet S) (h:∀ x∈S,f x≤g x) :
    lineMass f S≤lineMass g S := setLIntegral_mono' hS (fun x hx=>ENNReal.ofReal_le_ofReal (h x hx))
lemma lineMass_mono_set (f:ℝ→ℝ) {S T:Set ℝ} (h:S⊆T) : lineMass f S≤lineMass f T := lintegral_mono_set h
lemma lineMass_congr {f g:ℝ→ℝ} {S:Set ℝ} (hS:MeasurableSet S) (h:∀ x∈S,f x=g x) :
    lineMass f S=lineMass g S := le_antisymm (lineMass_mono hS (fun x hx=>(h x hx).le))
      (lineMass_mono hS (fun x hx=>(h x hx).ge))
lemma lineMass_mul {f:ℝ→ℝ} (c:ℝ) (hc:0≤c) (S:Set ℝ) :
    lineMass (fun s=>c*f s) S=ENNReal.ofReal c*lineMass f S := by
  unfold lineMass
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
lemma primitive_congr {f g:ℝ→ℝ} (t:ℝ) (h:∀ y∈Ioo 0 t,f y=g y) :
    primitive f t=primitive g t := by unfold primitive; rw [lineMass_congr measurableSet_Ioo h]

lemma primitive_upper {f:ℝ→ℝ} {t c:ℝ} (ht:0≤t) (hc:0≤c)
    (h:∀ s∈Ioo 0 t,f s≤c) : lineMass f (Ioo 0 t)≠∞ ∧ primitive f t≤c*t := by
  have H:=lineMass_mono (f:=f) (g:=fun _=>c) measurableSet_Ioo h
  rw [lineMass_const,sub_zero] at H
  have hn:ENNReal.ofReal c*ENNReal.ofReal t≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact ⟨ne_top_of_le_ne_top hn H,by simpa [primitive,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono hn H⟩

lemma primitive_lower {f:ℝ→ℝ} {t a b c:ℝ} (hfin:lineMass f (Ioo 0 t)≠∞) (hc:0≤c)
    (hab:a≤b) (hsub:Ioo a b⊆Ioo 0 t) (h:∀ s∈Ioo a b,c≤f s) : c*(b-a)≤primitive f t := by
  have H:= (lineMass_mono (f:=fun _=>c) (g:=f) measurableSet_Ioo h).trans (lineMass_mono_set f hsub)
  rw [lineMass_const] at H
  simpa [primitive,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using ENNReal.toReal_mono hfin H

lemma lineMass_rpow_tail {a t:ℝ} (ha:a < -1) (ht:0<t) :
    lineMass (fun s=>s^a) (Ioi t)=ENNReal.ofReal (-t^(a+1)/(a+1)) := by
  unfold lineMass
  have H:=ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha ht)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs=>Real.rpow_nonneg (ht.trans hs).le a))
  rw [←H,integral_Ioi_rpow_of_lt ha ht]
lemma lineMass_negTwo {t:ℝ} (ht:0<t) : lineMass (fun s=>s^(-2:ℝ)) (Ioi t)=ENNReal.ofReal (1/t) := by
  rw [lineMass_rpow_tail (by norm_num : (-2:ℝ)< -1) ht]
  norm_num [Real.rpow_neg_one,one_div]

lemma s_mul_negThree {s:ℝ} (hs:0<s) : s*s^(-3:ℝ)=s^(-2:ℝ) := by
  calc
    _ = s^((1:ℝ))*s^(-3:ℝ) := by rw [Real.rpow_one]
    _ = s^(1+(-3:ℝ)) := (Real.rpow_add hs _ _).symm
    _ = _ := by norm_num

/-- Tail of a primitive between s and B*s. Crude uniform upper bound is
sufficient for the counterexample; all integrals are actual Lebesgue ones. -/
lemma tail_bounds {V:ℝ→ℝ} {B t:ℝ} (hB:0≤B) (ht:0<t)
    (hlo:∀ s,0<s→s≤V s) (hhi:∀ s,0<s→V s≤B*s) :
    tailMass V t≠∞ ∧ 1/t≤tail V t ∧ tail V t≤B/t := by
  have H1:lineMass (fun s=>s^(-2:ℝ)) (Ioi t)≤tailMass V t := by
    apply lineMass_mono measurableSet_Ioi
    intro s hs
    have hs':0<s:=ht.trans hs
    rw [←s_mul_negThree hs']
    exact mul_le_mul_of_nonneg_right (hlo s hs') (Real.rpow_nonneg hs'.le _)
  have H2:tailMass V t≤lineMass (fun s=>B*s^(-2:ℝ)) (Ioi t) := by
    apply lineMass_mono measurableSet_Ioi
    intro s hs
    have hs':0<s:=ht.trans hs
    rw [←s_mul_negThree hs',←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hhi s hs') (Real.rpow_nonneg hs'.le _)
  rw [lineMass_negTwo ht] at H1
  rw [lineMass_mul B hB,lineMass_negTwo ht] at H2
  have hn:ENNReal.ofReal B*ENNReal.ofReal (1/t)≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hf:=ne_top_of_le_ne_top hn H2
  refine ⟨hf,?_,?_⟩
  · have H:=ENNReal.toReal_mono hf H1
    rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr ht.le)] at H
    exact H
  · have H:=ENNReal.toReal_mono hn H2
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB,ENNReal.toReal_ofReal (one_div_nonneg.mpr ht.le),mul_one_div] at H
    exact H

lemma vAng_bounds {M:ℝ} (hM:0≤M) (s:ℝ) : 1≤vAng M s ∧ vAng M s≤1+M := by
  unfold vAng
  have h1:=mul_nonneg hM (ind_nonneg (Ioo (2:ℝ) 4) s)
  have h2:=mul_le_mul_of_nonneg_left (ind_le_one (Ioo (2:ℝ) 4) s) hM
  constructor <;> linarith

lemma vAng_primitive {M t:ℝ} (hM:0≤M) (ht:0<t) :
    lineMass (vAng M) (Ioo 0 t)≠∞ ∧ t≤primitive (vAng M) t ∧ primitive (vAng M) t≤(1+M)*t := by
  have H:=primitive_upper ht.le (by positivity : 0≤1+M) (fun s hs=>(vAng_bounds hM s).2)
  refine ⟨H.1,?_,H.2⟩
  have h:=primitive_lower H.1 (by norm_num : (0:ℝ)≤1) ht.le (Subset.rfl : Ioo (0:ℝ) t⊆Ioo 0 t) (fun s hs=>(vAng_bounds hM s).1)
  simpa using h
lemma vAng_two {M:ℝ} (hM:0≤M) : primitive (vAng M) 2=2 := by
  have h: primitive (vAng M) 2=primitive (fun _=>1) 2:=primitive_congr 2 (fun s hs=>by
    unfold vAng
    rw [ind_out (show s∉Ioo (2:ℝ) 4 from fun h=>not_lt_of_ge hs.2.le h.1),mul_zero,add_zero])
  rw [h,primitive,lineMass_const]
  norm_num

lemma uAng_upper {r M t:ℝ} (hr:1≤r) (hM:0≤M) (ht:0<t) :
    lineMass (uAng r M) (Ioo 0 t)≠∞ ∧ primitive (uAng r M) t≤(1+M^r)*t^r := by
  let c:=t^(r-1)*(1+M^r)
  have hc:0≤c:=by dsimp [c]; positivity
  have H:=primitive_upper ht.le hc (f:=uAng r M) (fun s hs=>by
    unfold uAng
    rw [max_eq_right hs.1.le]
    apply mul_le_mul (Real.rpow_le_rpow hs.1.le hs.2.le (sub_nonneg.mpr hr)) _ (by positivity [ind_nonneg (Ioo (1:ℝ) 2) s]) (Real.rpow_nonneg ht.le _)
    have he:=mul_le_mul_of_nonneg_left (ind_le_one (Ioo (1:ℝ) 2) s) (Real.rpow_nonneg hM r)
    linarith)
  refine ⟨H.1,H.2.trans_eq ?_⟩
  dsimp [c]
  have Hpow:t^(r-1)*t=t^r:=by
    calc
      _ = t^(r-1)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = t^(r-1+1) := (Real.rpow_add ht _ _).symm
      _ = _ := by rw [show r-1+1=r by ring]
  calc
    _ = (1+M^r)*(t^(r-1)*t) := by ring
    _ = _ := by rw [Hpow]

lemma uAng_two_lower {r M:ℝ} (hr:1≤r) (hM:0≤M) : M^r≤primitive (uAng r M) 2 := by
  have hfin:lineMass (uAng r M) (Ioo 0 2)≠∞:=(uAng_upper hr hM (by norm_num)).1
  have hm:0≤M^r:=Real.rpow_nonneg hM r
  have H:=primitive_lower hfin hm (by norm_num : (1:ℝ)≤2)
    (fun s hs=>⟨by linarith [hs.1],hs.2⟩) (fun s hs=>by
      unfold uAng
      rw [max_eq_right (by linarith [hs.1]),ind_in hs,mul_one]
      have he:1≤s^(r-1):=Real.one_le_rpow hs.1.le (sub_nonneg.mpr hr)
      have hh:=mul_le_mul_of_nonneg_right he (by linarith : 0≤1+M^r)
      linarith)
  norm_num at H
  exact H

lemma uM_slice {r M y:ℝ} (hy:0<y) : uM r M (1,y)=uAng r M y := by
  unfold uM uAng
  rw [one_mul]
  have h : ((1,y):Point)∈Band 1 2 ↔ y∈Ioo (1:ℝ) 2 := by
    change 1*1<y ∧ y<2*1 ∧ (0< (1:ℝ) ∧ 0<y) ↔ 1<y ∧ y<2
    simp [hy]
  by_cases H:y∈Ioo (1:ℝ) 2
  · rw [ind_in H,ind_in (h.mpr H)]
  · rw [ind_out H,ind_out (fun he=>H (h.mp he))]
lemma vM_slice {M y:ℝ} (hy:0<y) : vM M (1,y)=vAng M y := by
  unfold vM vAng
  have h : ((1,y):Point)∈Band 2 4 ↔ y∈Ioo (2:ℝ) 4 := by
    change 2*1<y ∧ y<4*1 ∧ (0<(1:ℝ) ∧ 0<y) ↔ 2<y ∧ y<4
    simp [hy]
  by_cases H:y∈Ioo (2:ℝ) 4
  · rw [ind_in H,ind_in (h.mpr H)]
  · rw [ind_out H,ind_out (fun he=>H (h.mp he))]
end
end Barza
