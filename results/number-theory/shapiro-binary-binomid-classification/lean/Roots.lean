import Recurrence
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace SB
variable {K:Type*} [Field K] [CharZero K]

def PrimitiveRatio (r:ℕ) (z:K) : Prop :=
  z^r=1 ∧ ∀ k:ℕ,0<k→k<r→z^k≠1

lemma primitive_two {z:K} : PrimitiveRatio 2 z ↔ z+1=0 := by
  constructor
  · rintro ⟨h,hh⟩
    have H:(z-1)*(z+1)=0:=by linear_combination h
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (by simpa using hh 1 (by decide) (by decide)))
  · intro h
    have hz:z= -1:=by linear_combination h
    subst z
    constructor
    · norm_num
    · intro k hk hk'
      interval_cases k
      norm_num
lemma primitive_three {z:K} : PrimitiveRatio 3 z ↔ z^2+z+1=0 := by
  constructor
  · rintro ⟨h,hh⟩
    have H:(z-1)*(z^2+z+1)=0:=by linear_combination h
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (by simpa using hh 1 (by decide) (by decide)))
  · intro h
    have H:z^3=1:=by linear_combination (z-1)*h
    refine ⟨H,?_⟩
    intro k hk hk' hk0
    interval_cases k
    · simp at hk0
      rw [hk0] at h
      norm_num at h
    · have h1:z=1:=by linear_combination H-z*hk0
      rw [h1] at h
      norm_num at h
lemma primitive_four {z:K} : PrimitiveRatio 4 z ↔ z^2+1=0 := by
  constructor
  · rintro ⟨h,hh⟩
    have H:(z^2-1)*(z^2+1)=0:=by linear_combination h
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (hh 2 (by decide) (by decide)))
  · intro h
    have H:z^4=1:=by linear_combination (z^2-1)*h
    refine ⟨H,?_⟩
    intro k hk hk' hk0
    interval_cases k
    · simp at hk0
      rw [hk0] at h
      norm_num at h
    · rw [hk0] at h
      norm_num at h
    · have h1:z=1:=by linear_combination H-z*hk0
      rw [h1] at h
      norm_num at h
lemma primitive_six {z:K} : PrimitiveRatio 6 z ↔ z^2-z+1=0 := by
  constructor
  · rintro ⟨h,hh⟩
    have H:(z^3-1)*(z^3+1)=0:=by linear_combination h
    have hz:z^3+1=0:=(mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (hh 3 (by decide) (by decide)))
    have hh':(z+1)*(z^2-z+1)=0:=by linear_combination hz
    refine (mul_eq_zero.mp hh').resolve_left ?_
    intro h1
    have h2:z^2=1:=by linear_combination (z-1)*h1
    exact hh 2 (by decide) (by decide) h2
  · intro h
    have hz:z^3+1=0:=by linear_combination (z+1)*h
    have H:z^6=1:=by linear_combination (z^3-1)*hz
    refine ⟨H,?_⟩
    intro k hk hk' hk0
    interval_cases k
    · simp at hk0
      rw [hk0] at h
      norm_num at h
    · have h2:z= (2:K) := by linear_combination hk0-h
      rw [h2] at h
      norm_num at h
    · have : (2:K)=0:=by linear_combination hz-hk0
      norm_num at this
    · have h2:z= -1:=by linear_combination z*hz-hk0
      rw [h2] at h
      norm_num at h
    · have h2:z=1:=by linear_combination H-z*hk0
      rw [h2] at h
      norm_num at h

def SmallOrder (r:ℕ) : Prop := r=2 ∨ r=3 ∨ r=4 ∨ r=6

omit [CharZero K] in
lemma ratio_poly {p q a b:K} (hS:a+b=p) (hP:a*b=q) (hb:b≠0) :
    q*(a/b)^2+(2*q-p^2)*(a/b)+q=0 := by
  rw [←hS,←hP]
  field_simp
  ring

omit [CharZero K] in
lemma root_equation {p q a b:K} (hS:a+b=p) (hP:a*b=q) :
    a^2=p*a-q := by rw [←hS,←hP]; ring

omit [CharZero K] in
lemma root_powers {p q x:K} (h:x^2=p*x-q) :
    x^3=(p^2-q)*x-p*q ∧
    x^4=(p^3-2*p*q)*x+(q^2-p^2*q) ∧
    x^6=(p^4-3*p^2*q+q^2)*(p*x-q)-p*q*(p^2-2*q)*x := by
  have H3:x^3=(p^2-q)*x-p*q:=by linear_combination (x+p)*h
  have H4:x^4=(p^3-2*p*q)*x+(q^2-p^2*q):=by
    linear_combination x*H3+(p^2-q)*h
  refine ⟨H3,H4,?_⟩
  have H5:x^5=(p^4-3*p^2*q+q^2)*x-p*q*(p^2-2*q):=by
    linear_combination x*H4+(p^3-2*p*q)*h
  linear_combination x*H5+(p^4-3*p^2*q+q^2)*h

/-- Direct common-power identities for any root of the characteristic
    polynomial, without invoking Galois conjugacy. -/
theorem torsion_common_power {P Q C:ℤ} {r:ℕ} (H:TorsionCase P Q r C)
    {x:K} (hx:x^2=(P:K)*x-(Q:K)) : x^r=(C:K) := by
  obtain ⟨h3,h4,h6⟩:=root_powers hx
  rcases H.2 with ⟨hr,hp,hc⟩|⟨hr,hp,hc⟩|⟨hr,hp,hc⟩|⟨hr,hp,hc⟩
  · rw [hr,hc,Int.cast_neg,hx,hp,Int.cast_zero,zero_mul,zero_sub]
  · have Hq:(Q:K)=(P:K)^2:=by exact_mod_cast hp
    rw [hr,hc,Int.cast_neg,Int.cast_pow,h3,Hq]
    ring
  · have Hp:(P:K)^2=2*(Q:K):=by exact_mod_cast hp
    rw [hr,hc,Int.cast_neg,Int.cast_pow,h4]
    linear_combination ((P:K)*x-(Q:K))*Hp
  · have Hp:(P:K)^2=3*(Q:K):=by exact_mod_cast hp
    rw [hr,hc,Int.cast_neg,Int.cast_pow,h6]
    linear_combination ((P:K)^2*((P:K)*x-(Q:K))-(P:K)*(Q:K)*x)*Hp

/-- The order conditions are equivalent to the integer coefficient
    conditions. Only distinct nonzero roots are at issue. -/
theorem root_ratio_cases {P Q:ℤ} {a b:K}
    (hS:a+b=(P:K)) (hP:a*b=(Q:K)) (ha:a≠0) (hb:b≠0) :
    (PrimitiveRatio 2 (a/b) ↔ P=0) ∧
    (PrimitiveRatio 3 (a/b) ↔ Q=P^2) ∧
    (PrimitiveRatio 4 (a/b) ↔ P^2=2*Q) ∧
    (PrimitiveRatio 6 (a/b) ↔ P^2=3*Q) := by
  let z:=a/b
  have hz:z≠0:=div_ne_zero ha hb
  have hq:(Q:K)≠0:=by rw [←hP]; exact mul_ne_zero ha hb
  have H := ratio_poly hS hP hb
  change (Q:K)*z^2+(2*(Q:K)-(P:K)^2)*z+(Q:K)=0 at H
  change (PrimitiveRatio 2 z ↔ _) ∧ (PrimitiveRatio 3 z ↔ _) ∧
    (PrimitiveRatio 4 z ↔ _) ∧ (PrimitiveRatio 6 z ↔ _)
  rw [primitive_two,primitive_three,primitive_four,primitive_six]
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · intro h
      have hh:a+b=0:=by
        dsimp [z] at h
        field_simp at h
        simpa using h
      rw [hS] at hh
      exact_mod_cast hh
    · intro h
      have hh:a+b=0:=by rw [hS,h,Int.cast_zero]
      dsimp [z]
      field_simp
      simpa using hh
  · constructor
    · intro h
      have hh:((Q:K)-(P:K)^2)*z=0:=by linear_combination H-(Q:K)*h
      have he:(Q:K)=(P:K)^2:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz)
      exact_mod_cast he
    · intro h
      have he:(Q:K)=(P:K)^2:=by exact_mod_cast h
      have hh:(Q:K)*(z^2+z+1)=0:=by linear_combination H-z*(sub_eq_zero.mpr he)
      exact (mul_eq_zero.mp hh).resolve_left hq
  · constructor
    · intro h
      have hh:(2*(Q:K)-(P:K)^2)*z=0:=by linear_combination H-(Q:K)*h
      have he:(P:K)^2=2*(Q:K):=(sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz)).symm
      exact_mod_cast he
    · intro h
      have he:(P:K)^2=2*(Q:K):=by exact_mod_cast h
      have hh:(Q:K)*(z^2+1)=0:=by linear_combination H+z*(sub_eq_zero.mpr he)
      exact (mul_eq_zero.mp hh).resolve_left hq
  · constructor
    · intro h
      have hh:(3*(Q:K)-(P:K)^2)*z=0:=by linear_combination H-(Q:K)*h
      have he:(P:K)^2=3*(Q:K):=(sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz)).symm
      exact_mod_cast he
    · intro h
      have he:(P:K)^2=3*(Q:K):=by exact_mod_cast h
      have hh:(Q:K)*(z^2-z+1)=0:=by linear_combination H+z*(sub_eq_zero.mpr he)
      exact (mul_eq_zero.mp hh).resolve_left hq

/-- Exact root-based case of the original manuscript. Common powers and
    the order are theorem conclusions, not hidden hypotheses. -/
theorem torsion_case_root_iff {P Q C:ℤ} {r:ℕ} {a b:K}
    (hS:a+b=(P:K)) (hP:a*b=(Q:K)) (ha:a≠0) (hb:b≠0) :
    TorsionCase P Q r C ↔
      SmallOrder r ∧ PrimitiveRatio r (a/b) ∧ a^r=(C:K) ∧ b^r=(C:K) := by
  have hq:Q≠0:=by
    intro h
    have H:a*b=0:=by rw [hP,h,Int.cast_zero]
    exact mul_ne_zero ha hb H
  have cases := root_ratio_cases hS hP ha hb
  have ra := root_equation hS hP
  have rs:b+a=(P:K):=(add_comm _ _).trans hS
  have rp:b*a=(Q:K):=(mul_comm _ _).trans hP
  have rb := root_equation rs rp
  constructor
  · intro H
    refine ⟨?_,?_,torsion_common_power H ra,torsion_common_power H rb⟩
    · rcases H.2 with J|J|J|J <;> rw [J.1] <;> simp [SmallOrder]
    · rcases H.2 with ⟨hr,hp,hc⟩|⟨hr,hp,hc⟩|⟨hr,hp,hc⟩|⟨hr,hp,hc⟩
      · rw [hr]; exact cases.1.mpr hp
      · rw [hr]; exact cases.2.1.mpr hp
      · rw [hr]; exact cases.2.2.1.mpr hp
      · rw [hr]; exact cases.2.2.2.mpr hp
  · rintro ⟨hr,hprim,hca,hcb⟩
    rcases hr with hr|hr|hr|hr
    · subst r
      have hp:=cases.1.mp hprim
      have H:TorsionCase P Q 2 (-Q):=⟨hq,Or.inl ⟨rfl,hp,rfl⟩⟩
      have hC:=torsion_common_power H ra
      have he:C= -Q:=by exact_mod_cast hca.symm.trans hC
      exact he.symm ▸ H
    · subst r
      have hp:=cases.2.1.mp hprim
      have H:TorsionCase P Q 3 (-P^3):=⟨hq,Or.inr (Or.inl ⟨rfl,hp,rfl⟩)⟩
      have hC:=torsion_common_power H ra
      have he:C= -P^3:=by exact_mod_cast hca.symm.trans hC
      exact he.symm ▸ H
    · subst r
      have hp:=cases.2.2.1.mp hprim
      have H:TorsionCase P Q 4 (-Q^2):=⟨hq,Or.inr (Or.inr (Or.inl ⟨rfl,hp,rfl⟩))⟩
      have hC:=torsion_common_power H ra
      have he:C= -Q^2:=by exact_mod_cast hca.symm.trans hC
      exact he.symm ▸ H
    · subst r
      have hp:=cases.2.2.2.mp hprim
      have H:TorsionCase P Q 6 (-Q^3):=⟨hq,Or.inr (Or.inr (Or.inr ⟨rfl,hp,rfl⟩))⟩
      have hC:=torsion_common_power H ra
      have he:C= -Q^3:=by exact_mod_cast hca.symm.trans hC
      exact he.symm ▸ H

end SB
