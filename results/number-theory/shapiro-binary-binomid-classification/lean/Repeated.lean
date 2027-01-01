import Recurrence
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace SB
open Finset
open scoped BigOperators

lemma repeated_root_integer {P Q:ℤ} (h:P^2=4*Q) : ∃ a:ℤ,P=2*a∧Q=a^2 := by
  let a:=P/2
  have H:P=2*a+P%2:=by omega
  have Hmod:P%2=0:=by
    by_contra hn
    have Hodd:P=2*a+1:=by omega
    rw [Hodd] at h
    have Hcalc:(2*a+1)^2=4*(a^2+a)+1:=by ring
    rw [Hcalc] at h
    omega
  have he:P=2*a:=by omega
  refine ⟨a,he,?_⟩
  rw [he] at h
  nlinarith

lemma repeated_formula {a:ℤ} {F:Seq} (r:Rec (2*a) (a^2) F) (n:ℕ) :
    F (n+1)=(a*F 0+((n+1:ℕ):ℤ)*(F 1-a*F 0))*a^n := by
  induction n using Nat.twoStepInduction with
  | zero=>norm_num <;> ring
  | one=>
    have h:=r 0
    norm_num at h ⊢
    rw [h]
    ring
  | more n h1 h2=>
    have h:=r (n+1)
    change F (n+3)=2*a*F (n+2)-a^2*F (n+1) at h
    change F (n+3)=(a*F 0+((n+3:ℕ):ℤ)*(F 1-a*F 0))*a^(n+2)
    rw [h,h2,h1]
    simp only [Nat.cast_add,Nat.cast_ofNat,pow_succ]
    ring

/-- Elementary special case of the infinite-prime-divisor statement for
    linear polynomials. Construct a term with a prime outside all divisors
    of a prescribed nonzero M, using 1+3ABM². -/
theorem linear_new_prime (A B M:ℤ) (hA:A≠0) (hB:B≠0) (hM:M≠0) :
    ∃ (n p:ℕ),0<n∧p.Prime∧(p:ℤ)∣A+(n:ℤ)*B∧¬(p:ℤ)∣M := by
  let X:=A*B*M^2
  have hX:X≠0:=mul_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ hM)
  let L:=1+3*X
  have hL:L.natAbs≠1:=by
    intro he
    have h' : L.natAbs=(1:ℤ).natAbs:=by simpa using he
    rcases Int.natAbs_eq_iff.mp h' with hh|hh
    · change 1+3*X=1 at hh
      exact hX (by omega)
    · change 1+3*X= -1 at hh
      omega
  obtain ⟨p,hp,hpL⟩:=Nat.exists_prime_and_dvd hL
  have hpL' : (p:ℤ)∣L := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpL)
  have hN:0<3*A^2*M^2:=mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA)) (sq_pos_of_ne_zero hM)
  let n:ℕ:=(3*A^2*M^2).toNat
  have hn:(n:ℤ)=3*A^2*M^2:=Int.toNat_of_nonneg hN.le
  refine ⟨n,p,by omega,hp,?_,?_⟩
  · have H:A+(n:ℤ)*B=A*L:=by rw [hn]; unfold L X; ring
    rw [H]
    exact dvd_mul_of_dvd_right hpL' A
  · intro hm
    have hh : (p:ℤ)∣3*X := by
      obtain ⟨k,hk⟩:=hm
      refine ⟨3*A*B*M*k,?_⟩
      unfold X
      rw [hk]
      ring
    have hh1: (p:ℤ)∣(1:ℤ):=by
      have hh2:=dvd_sub hpL' hh
      simpa [L] using hh2
    have hp1 : p∣1 := Int.natCast_dvd_natCast.mp (by simpa using hh1)
    exact hp.ne_one (Nat.dvd_one.mp hp1)

def PrimeSupport (F:Seq) (M:ℤ) : Prop :=
  ∀ p:ℕ,p.Prime→∀ n:ℕ,(p:ℤ)∣F n→(p:ℤ)∣M

/-- If the repeated root case is genuine rather than geometric,
    a linear factor of its terms supplies a new prime. -/
theorem repeated_geometric {P Q M:ℤ} {F:Seq} (r:Rec P Q F) (hQ:Q≠0)
    (hF:F 0≠0) (hM:M≠0) (hdisc:P^2=4*Q) (hs:PrimeSupport F M) :
    Geometric (pos F) := by
  obtain ⟨a,ha,hqa⟩:=repeated_root_integer hdisc
  have ha0:a≠0:=by intro he; apply hQ; simp [hqa,he]
  have r' : Rec (2*a) (a^2) F := by simpa [ha,hqa] using r
  let B:=F 1-a*F 0
  by_cases hb:B=0
  · refine ⟨a,?_⟩
    intro n
    change F (n+2)=a*F (n+1)
    rw [repeated_formula r' (n+1),repeated_formula r' n]
    change (a*F 0+((n+2:ℕ):ℤ)*B)*a^(n+1)=a*((a*F 0+((n+1:ℕ):ℤ)*B)*a^n)
    rw [hb,pow_succ]
    ring
  · exfalso
    obtain ⟨n,p,hn,hp,hpdvd,hnot⟩:=linear_new_prime (a*F 0) B M (mul_ne_zero ha0 hF) hb hM
    have h : (p:ℤ)∣F n := by
      have he:n=n-1+1:=by omega
      nth_rw 1 [he]
      rw [repeated_formula r']
      apply dvd_mul_of_dvd_left
      change (p:ℤ)∣a*F 0+((n-1+1:ℕ):ℤ)*B
      rwa [←he]
    exact hnot (hs p hp n h)

end SB
