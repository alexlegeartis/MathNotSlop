import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section
abbrev Point := ℝ×ℝ

def Q : Set Point := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)

def Band (a b:ℝ) : Set Point := {z | a*z.1<z.2 ∧ z.2<b*z.1 ∧ z∈Q}

def Down (D:Set Point) : Prop := ∀ z∈D, ∀ w∈Q, w.1≤z.1 → w.2≤z.2 → w∈D

def BoundedDomain (D:Set Point) : Prop := MeasurableSet D ∧ D⊆Q ∧ Down D ∧
  (∃ R:ℝ,0<R ∧ D⊆Ioo (0:ℝ) R ×ˢ Ioo (0:ℝ) R) ∧ volume D≠0

def shrink (z:Point) : Point := (z.1/2,z.2)

def mass (w:Point→ℝ) (D:Set Point) : ℝ≥0∞ := ∫⁻ z in D, ENNReal.ofReal (w z)

def ind {X:Type*} (S:Set X) (x:X) : ℝ := S.indicator (fun _=>1) x
lemma ind_nonneg {X:Type*} (S:Set X) (x:X) : 0 ≤ ind S x := by
  classical
  by_cases h:x∈S <;> simp [ind,h]
lemma ind_le_one {X:Type*} (S:Set X) (x:X) : ind S x≤1 := by
  classical
  by_cases h:x∈S <;> simp [ind,h]
lemma ind_in {X:Type*} {S:Set X} {x:X} (h:x∈S) : ind S x=1 := by simp [ind,h]
lemma ind_out {X:Type*} {S:Set X} {x:X} (h:x∉S) : ind S x=0 := by simp [ind,h]
lemma measurable_ind {X:Type*} [MeasurableSpace X] {S:Set X} (h:MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator h
lemma measurable_Q : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
lemma measurable_Band (a b:ℝ) : MeasurableSet (Band a b) := by
  change MeasurableSet ({z:Point | a*z.1<z.2} ∩ ({z:Point | z.2<b*z.1} ∩ Q))
  exact (measurableSet_lt (show Measurable (fun z:Point=>a*z.1) from measurable_const.mul measurable_fst) measurable_snd).inter
    ((measurableSet_lt measurable_snd (show Measurable (fun z:Point=>b*z.1) from measurable_const.mul measurable_fst)).inter measurable_Q)

def phiM (M:ℝ) (s:ℝ) : ℝ := 1+M*ind (Ioo (1:ℝ) 2) s

def uAng (r M:ℝ) (y:ℝ) : ℝ := (max 0 y)^(r-1)*(1+M^r*ind (Ioo (1:ℝ) 2) y)
def vAng (M:ℝ) (y:ℝ) : ℝ := 1+M*ind (Ioo (2:ℝ) 4) y

def uM (r M:ℝ) (z:Point) : ℝ := (max 0 (z.1*z.2))^(r-1)*(1+M^r*ind (Band 1 2) z)
def vM (M:ℝ) (z:Point) : ℝ := 1+M*ind (Band 2 4) z

def uPhi (φ:ℝ→ℝ) (z:Point) : ℝ := by
  classical
  exact if z∈Q then φ (z.2/z.1) else 1

def vPhi (φ:ℝ→ℝ) (z:Point) : ℝ := uPhi φ (2*z.1,z.2)

lemma uM_nonneg {r M:ℝ} (hM:0≤M) (z:Point) : 0≤uM r M z := by
  unfold uM
  exact mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (by positivity [ind_nonneg (Band 1 2) z])
lemma vM_ge_one {M:ℝ} (hM:0≤M) (z:Point) : 1≤vM M z := by
  unfold vM
  linarith [mul_nonneg hM (ind_nonneg (Band 2 4) z)]
lemma uM_pos {r M:ℝ} (hM:0≤M) {z:Point} (hz:z∈Q) : 0<uM r M z := by
  have hz1:0<z.1:=hz.1
  have hz2:0<z.2:=hz.2
  unfold uM
  exact mul_pos (Real.rpow_pos_of_pos ((mul_pos hz1 hz2).trans_le (le_max_right _ _)) _) (by positivity [ind_nonneg (Band 1 2) z])
lemma measurable_uM {r M:ℝ} (hr:1≤r) : Measurable (uM r M) := by
  apply Measurable.mul
  · exact (Real.continuous_rpow_const (sub_nonneg.mpr hr)).measurable.comp
      (measurable_const.max (measurable_fst.mul measurable_snd))
  · exact measurable_const.add (measurable_const.mul (measurable_ind (measurable_Band 1 2)))
lemma measurable_vM (M:ℝ) : Measurable (vM M) :=
  measurable_const.add (measurable_const.mul (measurable_ind (measurable_Band 2 4)))
lemma measurable_uAng {r M:ℝ} (hr:1≤r) : Measurable (uAng r M) := by
  apply Measurable.mul
  · exact (Real.continuous_rpow_const (sub_nonneg.mpr hr)).measurable.comp (measurable_const.max measurable_id)
  · exact measurable_const.add (measurable_const.mul (measurable_ind measurableSet_Ioo))
lemma measurable_vAng (M:ℝ) : Measurable (vAng M) :=
  measurable_const.add (measurable_const.mul (measurable_ind measurableSet_Ioo))
lemma measurable_uPhi {φ:ℝ→ℝ} (hφ:Measurable φ) : Measurable (uPhi φ) := by
  classical
  unfold uPhi
  exact Measurable.ite measurable_Q (hφ.comp (measurable_snd.div measurable_fst)) measurable_const
lemma measurable_vPhi {φ:ℝ→ℝ} (hφ:Measurable φ) : Measurable (vPhi φ) :=
  (measurable_uPhi hφ).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
lemma uPhi_ge_one {φ:ℝ→ℝ} (hφ:∀ s,1≤φ s) (z:Point) : 1≤uPhi φ z := by
  classical
  unfold uPhi; split <;> simp [hφ]
lemma vPhi_ge_one {φ:ℝ→ℝ} (hφ:∀ s,1≤φ s) (z:Point) : 1≤vPhi φ z := uPhi_ge_one hφ _

/-- Homogeneity on the positive quadrant, with real degree. -/
def Homogeneous (w:Point→ℝ) (a:ℝ) : Prop :=
  ∀ c:ℝ,0<c → ∀ z∈Q, w (c*z.1,c*z.2)=c^a*w z

lemma band_scale {c:ℝ} (hc:0<c) (a b:ℝ) (z:Point) :
    (c*z.1,c*z.2)∈Band a b ↔ z∈Band a b := by
  change a*(c*z.1)<c*z.2 ∧ c*z.2<b*(c*z.1) ∧
    (0<c*z.1 ∧ 0<c*z.2) ↔ a*z.1<z.2 ∧ z.2<b*z.1 ∧ (0<z.1 ∧ 0<z.2)
  rw [show a*(c*z.1)=c*(a*z.1) by ring,show b*(c*z.1)=c*(b*z.1) by ring]
  simp only [mul_pos_iff_of_pos_left hc]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨lt_of_mul_lt_mul_left h1 hc.le,lt_of_mul_lt_mul_left h2 hc.le,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨mul_lt_mul_of_pos_left h1 hc,mul_lt_mul_of_pos_left h2 hc,h3⟩
lemma ind_band_scale {c:ℝ} (hc:0<c) (a b:ℝ) (z:Point) :
    ind (Band a b) (c*z.1,c*z.2)=ind (Band a b) z := by
  classical
  by_cases h:z∈Band a b
  · rw [ind_in h,ind_in ((band_scale hc a b z).mpr h)]
  · rw [ind_out h,ind_out (fun he=>h ((band_scale hc a b z).mp he))]
lemma uM_homogeneous (r M:ℝ) : Homogeneous (uM r M) (2*(r-1)) := by
  intro c hc z hz
  have hx:0<z.1:=hz.1
  have hy:0<z.2:=hz.2
  unfold uM
  rw [ind_band_scale hc, max_eq_right (mul_nonneg (mul_nonneg hc.le hx.le) (mul_nonneg hc.le hy.le)),
    max_eq_right (mul_nonneg hx.le hy.le),show c*z.1*(c*z.2)=c^2*(z.1*z.2) by ring,
    Real.mul_rpow (by positivity) (mul_nonneg hx.le hy.le),←Real.rpow_natCast_mul hc.le]
  norm_num; ring
lemma vM_homogeneous (M:ℝ) : Homogeneous (vM M) 0 := by
  intro c hc z hz
  unfold vM; rw [ind_band_scale hc,Real.rpow_zero,one_mul]
lemma uPhi_homogeneous (φ:ℝ→ℝ) : Homogeneous (uPhi φ) 0 := by
  intro c hc z hz
  have hx:0<z.1:=hz.1
  have hy:0<z.2:=hz.2
  have hz':(c*z.1,c*z.2)∈Q:=⟨mul_pos hc hx,mul_pos hc hy⟩
  classical
  rw [uPhi,uPhi,if_pos hz',if_pos hz,Real.rpow_zero,one_mul]
  congr 1
  field_simp [hc.ne',hx.ne']
lemma vPhi_homogeneous (φ:ℝ→ℝ) : Homogeneous (vPhi φ) 0 := by
  intro c hc z hz
  unfold vPhi
  have hx:0<z.1:=hz.1
  have hz':(2*z.1,z.2)∈Q:=⟨mul_pos (by norm_num) hx,hz.2⟩
  have he:2*(c*z.1)=c*(2*z.1):=by ring
  rw [he,uPhi_homogeneous φ c hc (2*z.1,z.2) hz']

/-- Angular primitives and tail integral; use real value only once their
finiteness and positivity have been proved. -/
def lineMass (f:ℝ→ℝ) (S:Set ℝ) : ℝ≥0∞ := ∫⁻ y in S, ENNReal.ofReal (f y)
def primitive (f:ℝ→ℝ) (t:ℝ) : ℝ := (lineMass f (Ioo 0 t)).toReal
def tailMass (f:ℝ→ℝ) (t:ℝ) : ℝ≥0∞ := lineMass (fun s=>f s*s^(-3:ℝ)) (Ioi t)
def tail (f:ℝ→ℝ) (t:ℝ) : ℝ := (tailMass f t).toReal

def angularPow (U V J:ℝ→ℝ) (r t:ℝ) : ℝ :=
  t^(-2*(r-1)) * U t / V t * (J t)^(1-r)

def angularTerm (U V J:ℝ→ℝ) (p q t:ℝ) : ℝ :=
  (t^(-2*(q/p-1))*U t/V t)^(1/q) * (J t)^(1/q-1/p)

def angular (U V J:ℝ→ℝ) (p q:ℝ) : ℝ≥0∞ :=
  ⨆ t: {t:ℝ // 0<t}, ENNReal.ofReal (angularTerm U V J p q t.val)

end
end Barza
