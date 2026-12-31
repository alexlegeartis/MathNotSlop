import Blocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p]

def baseSign (p : ℕ) (x : ZMod p) : ℝ := blockParity 1 (p/2) x

theorem baseSign_bound (x : ZMod p) : |baseSign p x|≤1 := blockParity_bound _ _ _
theorem baseSign_mean : avg (baseSign p)=0 :=
  blockParity_mean (by norm_num) (by simp; omega)

theorem baseSign_formula (hp : 2≤p) (x : ZMod p) :
  baseSign p x=if x.val<p/2 then 1 else if x.val<2*(p/2) then -1 else 0 := by
  have hq : 0<p/2:=by omega
  unfold baseSign blockParity blockFun
  norm_num [parity,negCount]
  by_cases h : x.val<p/2
  · have H : x.val<2*(p/2):=by omega
    simp [h,H,Nat.div_eq_of_lt h]
  · by_cases H : x.val<2*(p/2)
    · have hdiv : x.val/(p/2)=1:=by
        have h1 : 1≤x.val/(p/2):=(Nat.le_div_iff_mul_le hq).mpr (by omega)
        have h2 : x.val/(p/2)<2:=(Nat.div_lt_iff_lt_mul hq).mpr (by omega)
        omega
      simp [h,H,hdiv,show ¬p≤1 by omega]
    · simp [h,H]

theorem avg_translate (f : ZMod p→ℝ) (a : ZMod p) : avg (fun x=>f (x+a))=avg f := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x=>rfl)

theorem avg_translate_sub (f : ZMod p→ℝ) (a : ZMod p) : avg (fun x=>f (x-a))=avg f := by
  simp_rw [sub_eq_add_neg]
  exact avg_translate f (-a)

theorem avg_sum {I : Type*} (s : Finset I) (f : I→ZMod p→ℝ) :
  avg (fun x=>∑ i∈s,f i x)=∑ i∈s,avg (f i) := by
  unfold avg
  rw [sum_comm,mul_sum]

theorem shift_hat (f : ZMod p→ℝ) (a z : ZMod p) :
  hat (fun x=>f (x-a)) z=char (z*a)*hat f z := by
  unfold hat avgC
  calc
    _ = (p:ℂ)⁻¹*∑ x:ZMod p,char (z*a)*((f x:ℂ)*char (z*x)) := by
      congr 1
      apply Fintype.sum_equiv (Equiv.subRight a)
      intro x
      change (f (x-a):ℂ)*char (z*x)=char (z*a)*((f (x-a):ℂ)*char (z*(x-a)))
      rw [mul_left_comm,←char_add,←mul_add]
      congr 2
      ring
    _ = _ := by rw [←mul_sum]; ring

theorem hat_sum {I : Type*} (s : Finset I) (f : I→ZMod p→ℝ) (z : ZMod p) :
  hat (fun x=>∑ i∈s,f i x) z=∑ i∈s,hat (f i) z := by
  unfold hat avgC
  simp_rw [Complex.ofReal_sum,sum_mul]
  rw [sum_comm,mul_sum]

/-- At most three boundary locations of a translated half-circle step. -/
theorem sign_step_bound (hp : 3≤p) (j : ℕ) (hj : j<p) :
  |baseSign p ((j:ZMod p)-1)-baseSign p (j:ZMod p)|≤
    (if j=0 then (2:ℝ) else 0)+(if j=p/2 then 2 else 0)+(if j=2*(p/2) then 2 else 0) := by
  have H := abs_sub (baseSign p ((j:ZMod p)-1)) (baseSign p (j:ZMod p))
  have Hbound : |baseSign p ((j:ZMod p)-1)-baseSign p (j:ZMod p)|≤2 :=
    H.trans (by linarith [baseSign_bound ((j:ZMod p)-1),baseSign_bound (j:ZMod p)])
  by_cases h0 : j=0
  · rw [if_pos h0]; split_ifs <;> linarith
  by_cases h1 : j=p/2
  · rw [if_neg h0,if_pos h1]; split_ifs <;> linarith
  by_cases h2 : j=2*(p/2)
  · rw [if_neg h0,if_neg h1,if_pos h2]; linarith
  rw [if_neg h0,if_neg h1,if_neg h2]
  have E : (j:ZMod p)-1=((j-1:ℕ):ZMod p) := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [E,baseSign_formula (by omega),baseSign_formula (by omega),ZMod.val_natCast_of_lt hj,
      ZMod.val_natCast_of_lt (by omega : j-1<p)]
  have E1 : j-1<p/2 ↔ j<p/2 := by omega
  have E2 : j-1<2*(p/2) ↔ j<2*(p/2) := by omega
  simp [E1,E2]

theorem one_step_l1 (hp : 3≤p) : avg (fun x=>|baseSign p (x-1)-baseSign p x|)≤6/(p:ℝ) := by
  unfold avg
  rw [sum_zmod_cast]
  have H : (∑ j∈range p,|baseSign p ((j:ZMod p)-1)-baseSign p (j:ZMod p)|) ≤
      ∑ j∈range p,((if j=0 then (2:ℝ) else 0)+(if j=p/2 then 2 else 0)+(if j=2*(p/2) then 2 else 0)):=
    sum_le_sum (fun j hj=>sign_step_bound hp j (mem_range.mp hj))
  have H' : (∑ j∈range p,((if j=0 then (2:ℝ) else 0)+(if j=p/2 then 2 else 0)+(if j=2*(p/2) then 2 else 0)))≤6:=by
    simp only [sum_add_distrib,sum_ite_eq',mem_range]
    split_ifs <;> norm_num
  rw [div_eq_mul_inv,mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left (H.trans H') (inv_nonneg.mpr (Nat.cast_nonneg p))

theorem sign_shift_l1 (hp : 3≤p) (r : ℕ) :
  avg (fun x=>|baseSign p (x-(r:ZMod p))-baseSign p x|)≤6*(r:ℝ)/p := by
  induction r with
  | zero=>simp [avg_const]
  | succ r ih=>
    have H : avg (fun x=>|baseSign p (x-((r+1:ℕ):ZMod p))-baseSign p x|)≤
        avg (fun x=>|baseSign p (x-(r:ZMod p)-1)-baseSign p (x-(r:ZMod p))|+
          |baseSign p (x-(r:ZMod p))-baseSign p x|):=by
      apply avg_mono
      intro x
      rw [Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
      exact abs_sub_le _ _ _
    rw [avg_add,avg_translate_sub (fun x=>|baseSign p (x-1)-baseSign p x|)] at H
    have H' := H.trans (add_le_add (one_step_l1 hp) ih)
    have E : 6/(p:ℝ)+6*(r:ℝ)/p=6*((r+1:ℕ):ℝ)/p := by push_cast; ring
    exact H'.trans_eq E

/-- Discrete moving average of the sign, retaining its exact mean. -/
def smooth (p Q : ℕ) (x : ZMod p) : ℝ := (Q:ℝ)⁻¹*∑ r∈range Q,baseSign p (x-(r:ZMod p))

theorem smooth_mean (Q : ℕ) : avg (smooth p Q)=0 := by
  change avg (fun x=>(Q:ℝ)⁻¹*∑ r∈range Q,baseSign p (x-(r:ZMod p)))=0
  rw [avg_mul,avg_sum]
  simp [avg_translate_sub,baseSign_mean]

theorem smooth_bound {Q : ℕ} (hQ : 0<Q) (x : ZMod p) : |smooth p Q x|≤1 := by
  unfold smooth
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have H : |∑ r∈range Q,baseSign p (x-(r:ZMod p))|≤Q:=by
    apply (abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _r∈range Q,(1:ℝ):=sum_le_sum (fun r hr=>baseSign_bound _)
         _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
  rw [inv_mul_cancel₀ (by exact_mod_cast hQ.ne')]

theorem smooth_hat (Q : ℕ) (z : ZMod p) :
  hat (smooth p Q) z=(Q:ℂ)⁻¹*(∑ r∈range Q,char (z*(r:ZMod p)))*hat (baseSign p) z := by
  change hat (fun x=>(Q:ℝ)⁻¹*∑ r∈range Q,baseSign p (x-(r:ZMod p))) z=_
  rw [hat_scale,hat_sum]
  simp_rw [shift_hat]
  rw [←sum_mul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_assoc]

theorem smooth_l1_error (hp : 3≤p) {Q : ℕ} (hQ : 0<Q) :
  avg (fun x=>|smooth p Q x-baseSign p x|)≤6*(Q:ℝ)/p := by
  have hQ' : (Q:ℝ)≠0:=by exact_mod_cast hQ.ne'
  have H : ∀ x:ZMod p, |smooth p Q x-baseSign p x|≤
      (Q:ℝ)⁻¹*∑ r∈range Q,|baseSign p (x-(r:ZMod p))-baseSign p x| := by
    intro x
    have E : smooth p Q x-baseSign p x=(Q:ℝ)⁻¹*∑ r∈range Q,(baseSign p (x-(r:ZMod p))-baseSign p x):=by
      unfold smooth
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_sub,←mul_assoc,inv_mul_cancel₀ hQ',one_mul]
    rw [E,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have H' := avg_mono H
  rw [avg_mul,avg_sum] at H'
  apply H'.trans
  have Hbound : ∑ r∈range Q, avg (fun x=>|baseSign p (x-(r:ZMod p))-baseSign p x|)≤
        ∑ _r∈range Q,6*(Q:ℝ)/p := by
    apply sum_le_sum
    intro r hr
    apply (sign_shift_l1 hp r).trans
    gcongr
    exact_mod_cast (mem_range.mp hr).le
  have H'':=mul_le_mul_of_nonneg_left Hbound (inv_nonneg.mpr (Nat.cast_nonneg Q : 0≤(Q:ℝ)))
  simp only [sum_const,card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hQ',one_mul] at H''
  exact H''

end
end CrootLev
