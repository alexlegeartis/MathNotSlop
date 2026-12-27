import Wythoff.Numbers

namespace Wythoff

/-- For nonnegative arguments the positive root in s is φ n. -/
def E (n s : Int) := s*s - n*(n+s)

private theorem stepE (n s : Nat) :
    E s ((s: Int)+n) = - E n s ∧
    E ((s:Int)+1) ((s:Int)+n+2) = 3*(n:Int)-s+1-E n s := by
  unfold E
  constructor <;> grind

private theorem shiftE (n s : Int) : E n (s+1) = E n s + 2*s+1-n := by
  unfold E; grind

private theorem estimate {n s q : Nat} (h : Path n s q) :
    3*n ≤ 2*s ∧ s ≤ 2*n ∧
      (n = 0 ∨ (-(n:Int) < E n s ∧ E n s < s ∧ (width q = 2 → E n s ≤ n) ∧
        ((eps q = 1 ∧ 0 < E n s) ∨ (eps q = 0 ∧ E n s < 0)))) := by
  induction h with
  | root => exact ⟨by decide,by decide,.inl rfl⟩
  | @step n s q b h hb ih =>
    obtain ⟨hs,ht,he⟩ := ih
    obtain ⟨_,hw,_,_,_,_,_,_,_,hz,_,ho⟩ := row_ok h.bound
    have hd := h.zero_or_pos
    have : b=0 ∨ b=1 := by omega
    rcases this with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero, Int.natCast_add, (stepE n s).1]
      split at hz <;> omega
    · have hq := (ho hb).2
      have hh : E (0:Int) 0 = 0 := by decide
      have hh' : n = 0 → E n s = 0 := by
        intro hn
        have : s = 0 := by omega
        subst s n; exact hh
      simp only [Nat.mul_one, Int.natCast_add, Int.natCast_one, show ((2:Nat):Int) = 2 from rfl, (stepE n s).2]
      omega

noncomputable section

/-- Exact integer encoding of p = floor(n*(1+sqrt(5))/2). -/
def GoldenFloor (n p : Nat) : Prop := E n p ≤ 0 ∧ 0 < E n ((p:Int)+1)

theorem golden (n : Nat) : GoldenFloor n (P n) := by
  have hp := a_eq false n
  have hq := (row_ok (q_lt n)).2.2.1
  change P n + 2 = S n + (2 - eps (Q n)) at hp
  obtain ⟨_,_,he⟩ := estimate (path n)
  have hn := (path n).zero_or_pos
  unfold GoldenFloor
  rcases he with rfl | ⟨_,_,_,⟨e,_⟩ | ⟨e,_⟩⟩
  · have : P 0 = 0 := by
      rw [Q_zero, S_zero] at hp
      have : eps 164 = 0 := by decide
      omega
    rw [this]
    decide
  · have t := shiftE n (P n)
    have eq : (P n:Int)+1 = S n := by omega
    rw [eq] at t ⊢
    omega
  · rw [show P n = S n by omega, shiftE]
    omega

def A (n : Nat) : Int := (plusA (Q n) : Int) - 1
def D (n : Nat) : Int := (plusD (Q n) : Int) - 4

theorem formula (n : Nat) :
    (a true n : Int) = P n + A n ∧ (b true n : Int) = (a true n : Int) + n + D n ∧
    -1 ≤ A n ∧ A n ≤ 2 ∧ -4 ≤ D n ∧ D n ≤ 2 := by
  have h0 := a_eq false n
  have h1 := a_eq true n
  have hd := d_eq true n
  obtain ⟨_,_,_,_,_,_⟩ := row_ok (q_lt n)
  unfold P A D b
  unfold oa at h0 h1
  unfold od at hd
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 hd
  omega

end
end Wythoff
