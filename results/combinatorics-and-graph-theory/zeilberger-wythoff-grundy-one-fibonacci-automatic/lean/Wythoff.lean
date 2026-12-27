import Wythoff.Reader

namespace Wythoff

/-- The prize characterization by index, allowing both orientations. -/
theorem grundy_one (x y : Nat) :
    G x y = 1 ↔ ∃ n, (x,y) = pairAt n ∨ (y,x) = pairAt n := by
  rw [(layers x y).2]
  simp only [Pair, pairAt_eq, Prod.mk.injEq, and_comm (a := y = a true _) (b := x = b true _)]

theorem formula_at (n : Nat) :
    GoldenFloor n (P n) ∧
    ((pairAt n).1 : Int) = P n + A n ∧
    ((pairAt n).2 : Int) = (pairAt n).1 + (n:Int) + D n ∧
    -1 ≤ A n ∧ A n ≤ 2 ∧ -4 ≤ D n ∧ D n ≤ 2 := by
  rw [pairAt_eq]
  exact ⟨golden n, formula n⟩

private theorem cannot_cross {n p q : Nat} (hp : GoldenFloor n p) (hq : GoldenFloor n q) :
    q ≤ p := by
  have h1 := hp.2
  have h2 := hq.1
  unfold E at h1 h2
  have h3 : (n : Int) < p+1 := by
    by_cases h : (n:Int) < p+1
    · exact h
    have h4 : ((p:Int)+1)*((p:Int)+1) ≤ (n:Int)*(n+((p:Int)+1)) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases h : q ≤ p
  · exact h
  have hh : (0:Int) ≤ ((q:Int)-((p:Int)+1))*((q:Int)+(p:Int)+1-n) :=
    Int.mul_nonneg (by omega) (by omega)
  have eq : ((q:Int)-((p:Int)+1))*((q:Int)+(p:Int)+1-n) =
      E n q - E n ((p:Int)+1) := by unfold E; grind
  unfold E at eq
  omega

/-- A single statement of the signed formula in the note. The integer
inequalities in GoldenFloor specify floor(φ n) without a real-number library. -/
theorem zeilberger (x y : Nat) :
    G x y = 1 ↔ ∃ n p : Nat, GoldenFloor n p ∧
      (((x:Int) = p + A n ∧ (y:Int) = (x:Int) + n + D n) ∨
       ((y:Int) = p + A n ∧ (x:Int) = (y:Int) + n + D n)) := by
  rw [grundy_one]
  simp only [Prod.ext_iff]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨hg,ha,hb,_⟩ := formula_at n
    exact ⟨n,P n,hg,by omega⟩
  · rintro ⟨n,p,hg,h⟩
    obtain ⟨hf,ha,hb,_⟩ := formula_at n
    have := cannot_cross hg hf
    have := cannot_cross hf hg
    exact ⟨n,by omega⟩

theorem ordered (n m : Nat) (h : n < m) :
    (pairAt n).1 < (pairAt m).1 ∧ (pairAt n).1 ≤ (pairAt n).2 := by
  rw [pairAt_eq, pairAt_eq]
  exact ⟨increasing true h, Nat.le_add_right _ _⟩

/-- The executable seven-index decision procedure. -/
theorem test_correct (x y : Nat) : test x y = true ↔ G x y = 1 := by
  rw [grundy_one]
  simp only [test, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨_,h⟩
  · rintro ⟨n,h⟩
    have e : max x y - min x y = d true n := by
      rw [pairAt_eq] at h
      simp only [Prod.mk.injEq,b] at h
      omega
    have := bounds true n
    refine ⟨n-(max x y-min x y-2),by omega,?_⟩
    rw [show max x y-min x y-2+(n-(max x y-min x y-2)) = n by omega]
    exact h

/-- The 825-state synchronous recognizer on greedily encoded inputs. -/
theorem recognize_correct (x y : Nat) : recognize x y = true ↔ G x y = 1 := by
  simpa only [recognize, (digits_spec x).2, (digits_spec y).2] using
    scan_correct (digits_spec x).1 (digits_spec y).1

end Wythoff

#print axioms Wythoff.zeilberger
#print axioms Wythoff.grundy_one
#print axioms Wythoff.formula_at
#print axioms Wythoff.ordered
#print axioms Wythoff.mex_certificate
#print axioms Wythoff.test_correct
#print axioms Wythoff.scan_correct
#print axioms Wythoff.recognize_correct
#print axioms Wythoff.digit_bound
