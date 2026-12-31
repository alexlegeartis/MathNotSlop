import Hyperbolic
import ProfileIndex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

abbrev Mean := ℝ→ℝ→ℝ

def asinhFormula (x:ℝ) : ℝ := Real.log (x+Real.sqrt (x^2+1))

-- The literal functions in the source; positive inputs are the domain.
def V (a b:ℝ) : ℝ :=
  if a=b then a else (b-a)/(Real.sqrt 2*asinhFormula ((b-a)/Real.sqrt (2*a*b)))

def I1 (x:ℝ) : ℝ := ∫ s in (0:ℝ)..x,S s/s
def I2 (x:ℝ) : ℝ := ∫ s in (0:ℝ)..x,T s/s

def R1 (a b:ℝ) : ℝ := if a=b then a else (b-a)/I1 (Real.log (b/a))
def R2 (a b:ℝ) : ℝ := if a=b then a else (b-a)/I2 (Real.log (b/a))

def reg (m:Mean) (t:ℝ) : ℝ :=
  Real.exp t * deriv (fun x:ℝ=>(x-1)/m x 1) (Real.exp t)

-- Standard hyperbolic parameterization, proved here.
theorem cosh_surj {z:ℝ} (hz:1≤z) : ∃ t:ℝ,0≤t∧C t=z := by
  let b := z+1
  have hb : 0≤b := by dsimp [b]; linarith
  have hc : z≤C b := by
    have H := Cquadratic hb
    dsimp [b] at *
    nlinarith
  have H := intermediate_value_Icc hb cosh_cont.continuousOn
  obtain ⟨t,ht,he⟩ := H (show z∈Icc (C 0) (C b) from ⟨by simpa using hz,hc⟩)
  exact ⟨t,ht.1,he⟩

def zparam (z:ℝ) : ℝ := if hz:1≤z then Classical.choose (cosh_surj hz) else 0

theorem zparam_spec {z:ℝ} (hz:1≤z) : 0≤zparam z ∧ C (zparam z)=z := by
  unfold zparam
  rw [dif_pos hz]
  exact Classical.choose_spec (cosh_surj hz)

theorem zparam_cosh {t:ℝ} (ht:0≤t) : zparam (C t)=t := by
  have H := zparam_spec (Cone t)
  exact cosh_strict.injOn H.1 ht H.2

-- The generated regularized function F_m(A/G), with cosh parameter;
-- source Lemma 2.1 / Lemma 2.3 justify the regularization formula.
def zProfile (m:Mean) (z:ℝ) : ℝ := reg m (zparam z)

theorem zProfile_cosh {m:Mean} {t:ℝ} (ht:0≤t) : zProfile m (C t)=reg m t := by
  unfold zProfile
  rw [zparam_cosh ht]

theorem cosh_bounds {t:ℝ} (ht:0≤t) :
    C t-Real.sqrt ((C t)^2-1)=Real.exp (-t) ∧
    C t+Real.sqrt ((C t)^2-1)=Real.exp t := by
  have H : (C t)^2-1=(S t)^2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [H,Real.sqrt_sq (Snonneg ht)]
  exact ⟨Real.cosh_sub_sinh _,Real.cosh_add_sinh _⟩

def zAllowed (m:Mean) (p:ℝ) : Prop :=
  ∀ z:ℝ,1≤z→z-Real.sqrt (z^2-1)≤(zProfile m z)^p ∧
    (zProfile m z)^p≤z+Real.sqrt (z^2-1)

def meanIndex (m:Mean) : ENNReal :=
  sSup (ENNReal.ofReal '' {s:ℝ | 0≤s ∧ ∀ p:ℝ,0≤p→p≤s→zAllowed m p})

theorem zAllowed_iff (m:Mean) (p:ℝ) : zAllowed m p ↔ expAllowed (reg m) p := by
  constructor
  · intro h t ht
    have H := h (C t) (Cone t)
    rwa [zProfile_cosh ht,(cosh_bounds ht).1,(cosh_bounds ht).2] at H
  · intro h z hz
    obtain ⟨t,ht,rfl⟩ := cosh_surj hz
    rw [zProfile_cosh ht,(cosh_bounds ht).1,(cosh_bounds ht).2]
    exact h t ht

theorem meanIndex_eq (m:Mean) : meanIndex m=profileIndex (reg m) := by
  unfold meanIndex profileIndex indexSet
  congr 2
  ext s
  simp only [mem_setOf_eq,zAllowed_iff]

def FV (t:ℝ) : ℝ := Real.sqrt ((C t+1)/(2*C t))
def FR2 (t:ℝ) : ℝ := if t=0 then 1 else T t/t

-- Explicit previously established regularization profiles; not the
-- sought indices. Raïssouli (2016), Thm 8.1(i), Prop 8.4.
structure RegularizationPrior : Prop where
  V_eq : ∀ t:ℝ,0≤t→ reg V t=FV t
  R1_eq : ∀ t:ℝ,0≤t→ reg R1 t=Sratio t
  R2_eq : ∀ t:ℝ,0≤t→ reg R2 t=FR2 t

theorem profileIndex_congr {F G:ℝ→ℝ} (H:∀ t,0≤t→F t=G t) :
    profileIndex F=profileIndex G := by
  unfold profileIndex
  congr 2
  ext s
  constructor <;> rintro ⟨hs,h⟩ <;> refine ⟨hs,?_⟩
  · intro p hp hps t ht
    simpa only [H t ht] using h p hp hps t ht
  · intro p hp hps t ht
    simpa only [← H t ht] using h p hp hps t ht

end Raissouli
