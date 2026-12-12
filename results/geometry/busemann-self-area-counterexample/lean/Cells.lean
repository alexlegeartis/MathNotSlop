import Polynomials

namespace BusemannCertificate

def castList (q : List ℚ) : List ℝ := q.map fun x : ℚ => (x : ℝ)

@[simp] theorem cast_add (a b : List ℚ) :
    castList (add a b) = add (castList a) (castList b) := by
  induction a generalizing b with
  | nil => simp [castList,add]
  | cons x a ih =>
    cases b with
    | nil => simp [castList,add]
    | cons y b =>
      change (↑(x+y) : ℝ) :: castList (add a b) = ((x : ℝ)+(y : ℝ)) :: add (castList a) (castList b)
      rw [ih,Rat.cast_add]

@[simp] theorem cast_scale (a : ℚ) (b : List ℚ) :
    castList (scale a b) = scale (a : ℝ) (castList b) := by
  simp [castList,scale,List.map_map,Function.comp_def]

@[simp] theorem cast_mul (a b : List ℚ) :
    castList (mul a b) = mul (castList a) (castList b) := by
  induction a with
  | nil => simp [castList,mul]
  | cons x a ih =>
    rw [mul, cast_add, cast_scale]
    simp only [castList,List.map_cons,Rat.cast_zero] at ih ⊢
    rw [ih]
    rfl

@[simp] theorem cast_neg (a : List ℚ) :
    castList (neg a) = neg (castList a) := by
  simp [castList,neg,List.map_map,Function.comp_def]

@[simp] theorem cast_subst (a h : ℚ) (p : List ℚ) :
    castList (substAffine a h p) = substAffine (a : ℝ) (h : ℝ) (castList p) := by
  induction p with
  | nil => simp [castList,substAffine]
  | cons b p ih =>
    rw [substAffine,cast_add,cast_mul,ih]
    rfl

@[simp] theorem cast_negSum (as : List ℚ) :
    ((negSum as : ℚ) : ℝ) = negSum (castList as) := by
  induction as with
  | nil => simp [negSum,castList]
  | cons a as ih =>
    change (((min a 0) + negSum as : ℚ) : ℝ) =
      min (a : ℝ) 0 + negSum (castList as)
    rw [Rat.cast_add,ih]
    congr 1
    by_cases h : a ≤ 0
    · have h' : (a : ℝ) ≤ 0 := by exact_mod_cast h
      rw [min_eq_left h,min_eq_left h']
    · have h' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
      rw [min_eq_right (le_of_lt (lt_of_not_ge h)),min_eq_right h']
      simp

@[simp] theorem cast_lower (as : List ℚ) :
    ((lower as : ℚ) : ℝ) = lower (castList as) := by
  cases as with
  | nil => simp [lower,castList]
  | cons a as =>
    change (((a + negSum as : ℚ)) : ℝ) = (a : ℝ) + negSum (castList as)
    rw [Rat.cast_add,cast_negSum]

theorem cellPos (P : List ℚ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (h : 0 < lower P) :
    0 < eval u (castList P) := by
  have hh : (0 : ℝ) < ((lower P : ℚ) : ℝ) := by exact_mod_cast h
  rw [cast_lower] at hh
  exact hh.trans_le (eval_ge_lower u h0 h1 _)

theorem cellUpper (P N Q : List ℚ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hp : 0 < lower P) (h : 0 ≤ lower (add (mul P Q) (neg N))) :
    eval u (castList N) / eval u (castList P) ≤ eval u (castList Q) := by
  have hp' := cellPos P u h0 h1 hp
  have hn : (0 : ℝ) ≤ ((lower (add (mul P Q) (neg N)) : ℚ) : ℝ) := by exact_mod_cast h
  rw [cast_lower] at hn
  have H := hn.trans (eval_ge_lower u h0 h1 _)
  simp only [cast_add,cast_mul,cast_neg,eval_add,eval_mul,eval_neg] at H
  apply (div_le_iff₀ hp').mpr
  nlinarith

end BusemannCertificate
#print axioms BusemannCertificate.cellUpper
