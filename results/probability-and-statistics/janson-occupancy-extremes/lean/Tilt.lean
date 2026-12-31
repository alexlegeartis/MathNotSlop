import Discrete
import SparseLimit
import Mathlib.Analysis.SpecificLimits.Normed
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def Phi (w : ℕ→ℝ) (t : ℝ) : ℝ := ∑' k : ℕ,w k*t^k
def TiltOK (w : ℕ→ℝ) (t : ℝ) : Prop :=
  0<t ∧ Summable (fun k : ℕ => w k*t^k)

theorem Phi_pos (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) {t : ℝ} (ht : TiltOK w t) : 0<Phi w t := by
  have H := ht.2.le_tsum 0 (fun k _ => mul_nonneg (hw k) (pow_nonneg ht.1.le _))
  simp only [pow_zero,mul_one] at H
  exact h0.trans_le H

def tilt (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (t : ℝ) (ht : TiltOK w t) : DLaw ℕ := by
  have hPhi := Phi_pos w hw h0 ht
  have hs : Summable (fun k : ℕ => w k*t^k/Phi w t) := ht.2.div_const _
  have hn (k : ℕ) : 0≤w k*t^k/Phi w t := div_nonneg (mul_nonneg (hw k) (pow_nonneg ht.1.le _)) hPhi.le
  refine ⟨fun k => ENNReal.ofReal (w k*t^k/Phi w t),?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs,tsum_div_const]
  change ENNReal.ofReal (Phi w t/Phi w t)=1
  rw [div_self hPhi.ne',ENNReal.ofReal_one]

theorem tilt_mass (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) {t : ℝ} (ht : TiltOK w t) (k : ℕ) :
    tilt w hw h0 t ht k=ENNReal.ofReal (w k*t^k/Phi w t) := rfl

theorem tilt_mass_real (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) {t : ℝ} (ht : TiltOK w t) (k : ℕ) :
    (tilt w hw h0 t ht k).toReal=w k*t^k/Phi w t := by
  rw [tilt_mass,ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (hw k) (pow_nonneg ht.1.le _)) (Phi_pos w hw h0 ht).le

def meanE (p : DLaw ℕ) : ℝ≥0∞ := ∑' k : ℕ,(k:ℝ≥0∞)*p k
def meanR (p : DLaw ℕ) : ℝ := (meanE p).toReal
def squareTail (p : DLaw ℕ) (H : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ,if H≤k then (k:ℝ≥0∞)^2*p k else 0
def varianceR (p : DLaw ℕ) : ℝ := (squareTail p 0).toReal-(meanR p)^2

def sumValue {n : ℕ} (x : Fin n→ℕ) : ℕ := ∑ i,x i

def sumMass (p : DLaw ℕ) (n m : ℕ) : ℝ≥0∞ := (iid p n).prob {x | sumValue x=m}

theorem sumValue_cons {n : ℕ} (k : ℕ) (x : Fin n→ℕ) : sumValue (Fin.cons k x)=k+sumValue x := by simp [sumValue,Fin.sum_univ_succ]

theorem sumMass_zero (p : DLaw ℕ) (m : ℕ) : sumMass p 0 m=if m=0 then 1 else 0 := by
  classical
  by_cases h : m=0
  · have E : {x : Fin 0→ℕ | sumValue x=m}=univ := by ext x; simp [sumValue,h]
    rw [sumMass,E,prob_univ,if_pos h]
  · have E : {x : Fin 0→ℕ | sumValue x=m}=∅ := by ext x; simp [sumValue,h,Ne.symm h]
    rw [sumMass,E,prob_empty,if_neg h]

theorem sumMass_succ (p : DLaw ℕ) (n m : ℕ) :
    sumMass p (n+1) m = ∑' k : ℕ, if k≤m then p k*sumMass p n (m-k) else 0 := by
  classical
  unfold sumMass DLaw.prob
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq,ENNReal.tsum_prod']
  simp only [Set.mem_setOf_eq,Fin.consEquiv_apply]
  -- remove the subtype/decision-instance wrappers by explicit congruence
  change (∑' k : ℕ,∑' x : Fin n→ℕ, if sumValue (Fin.cons k x)=m then iidMass p (Fin.cons k x) else 0)=_
  apply tsum_congr; intro k
  by_cases h : k≤m
  · simp only [h,if_true,sumValue_cons,iidMass_cons]
    have E (x : Fin n→ℕ) : (if k+sumValue x=m then p k*iidMass p x else 0)=p k*(if sumValue x=m-k then iidMass p x else 0) := by
      have hh : k+sumValue x=m ↔ sumValue x=m-k := by omega
      simp only [hh]; split_ifs <;> simp
    simp_rw [E,ENNReal.tsum_mul_left]
    congr 1
  · simp only [h,if_false,sumValue_cons]
    have E (x : Fin n→ℕ) : ¬k+sumValue x=m := by omega
    simp [E]

end
end Janson

