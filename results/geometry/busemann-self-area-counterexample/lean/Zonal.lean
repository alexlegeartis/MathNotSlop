import Integrate
import Mathlib.Algebra.Order.Floor.Ring

namespace BusemannCertificate

theorem onUnit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 < value R x ∧ 0 < value T x ∧ 0 < value M x ∧ 0 < value Den x := by
  rcases h1.eq_or_lt with he | ht
  · subst x
    have h := concreteCell 127 (by decide) 1 (by norm_num) (by norm_num)
    norm_num at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · let i := ⌊128*x⌋₊
    have hi : i < 128 := by
      exact (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)
    have lil : (i : ℝ) ≤ 128*x := Nat.floor_le (by positivity)
    have lig : (128*x) < (i : ℝ)+1 := Nat.lt_floor_add_one _
    let u : ℝ := 128*x-i
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have e : (i : ℝ)/128 + u/128 = x := by dsimp [u]; ring
    have h := concreteCell i hi u hu0 hu1
    dsimp only at h
    rw [e] at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

@[simp] theorem value_add (a b : QPoly) (x : ℝ) :
    value (add a b) x = value a x + value b x := by simp [value,eval_add]
@[simp] theorem value_mul (a b : QPoly) (x : ℝ) :
    value (mul a b) x = value a x * value b x := by simp [value,eval_mul]
@[simp] theorem value_sub (a b : QPoly) (x : ℝ) :
    value (subP a b) x = value a x - value b x := by
  simp [subP,value,eval_add,eval_neg,sub_eq_add_neg]
@[simp] theorem value_scal (a : ℚ) (b : QPoly) (x : ℝ) :
    value (scale a b) x = (a : ℝ) * value b x := by simp [value,eval_scale]
@[simp] theorem value_pow (a : QPoly) (k : ℕ) (x : ℝ) :
    value (powP a k) x = value a x ^ k := by
  induction k with
  | zero => simp [powP,value,castList,eval]
  | succ k ih => simp [powP,ih,pow_succ,mul_comm]
@[simp] theorem value_X (x : ℝ) : value X x = x := by
  simp [X,value,castList,eval]

theorem normal_identity (r d x : ℝ) :
    r^2+(1-x^2)*d^2-(r*x-(1-x^2)*d)^2 = (1-x^2)*(r+x*d)^2 := by ring

theorem denominator_form (x : ℝ) (hu : value U x ≠ 0) :
    value Den x / value U x ^ 6 =
      ((List.range 7).map (fun j => (coeff j : ℝ) * (value W x / value U x)^j)).sum := by
  let denTerm := fun j => scale (coeff j) (mul (powP W j) (powP U (6-j)))
  have sum_form : ∀ l : List Nat,
      value (l.foldr (fun j acc => add (denTerm j) acc) []) x =
      (l.map (fun j => value (denTerm j) x)).sum := by
    intro l
    induction l with
    | nil => simp [value,castList,eval]
    | cons j l ih => simp [ih]
  change value ((List.range 7).foldr (fun j acc => add (denTerm j) acc) []) x / value U x ^ 6 = _
  rw [sum_form]
  let f := fun j => value (denTerm j) x
  have eqTerm : ∀ j ∈ List.range 7,
      f j / value U x ^ 6 = (coeff j : ℝ)*(value W x / value U x)^j := by
    intro j hj
    have jle : j ≤ 6 := by have := List.mem_range.mp hj; omega
    dsimp [f,denTerm]
    simp only [value_scal,value_mul,value_pow,div_pow]
    field_simp
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel jle]
  have hsum : ∀ l : List Nat, (∀ j ∈ l, j ∈ List.range 7) →
      ((l.map f).sum) / value U x ^ 6 =
        (l.map (fun j => (coeff j : ℝ) * (value W x / value U x)^j)).sum := by
    intro l hh
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,add_div]
      rw [ih (fun _ hw => hh _ (List.mem_cons_of_mem _ hw)), eqTerm _ (hh _ (List.mem_cons_self ..))]
  exact hsum _ (fun _ h => h)

end BusemannCertificate
#print axioms BusemannCertificate.denominator_form
