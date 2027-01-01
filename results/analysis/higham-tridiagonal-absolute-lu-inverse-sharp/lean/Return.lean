import Model
namespace Tridiag
noncomputable section

/-- Signed continued fraction for excursions to the right of i, up to i+n. -/
def rightRet (p:ℕ→ℝ) : ℕ→ℕ→ℝ
  | i,0 => 0
  | i,n+1 => p i/(1-rightRet p (i+1) n)

/-- Positive comparison continued fraction. -/
def posRet (a b:ℕ→ℝ) (i n:ℕ) : ℝ := rightRet (fun j=>|pair a b j|) i n

lemma posRet_zero (a b:ℕ→ℝ) (i:ℕ):posRet a b i 0=0:=rfl
lemma posRet_succ (a b:ℕ→ℝ) (i n:ℕ):
    posRet a b i (n+1)=|pair a b i|/(1-posRet a b (i+1) n):=rfl

lemma posRet_bounds {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    0 ≤ posRet a b i n ∧ posRet a b i n ≤ |a i| := by
  induction n generalizing i with
  | zero => simp [posRet_zero]
  | succ n ih =>
    have H:=ih (i+1)
    have hden:0<1-posRet a b (i+1) n:=by linarith [hd (i+1),abs_nonneg (b (i+1)),H.2]
    have hb:|b (i+1)| ≤ 1-posRet a b (i+1) n:=by linarith [hd (i+1),H.2]
    rw [posRet_succ,pair,abs_mul]
    exact ⟨div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden.le,
      (div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left hb (abs_nonneg _))⟩

lemma posRet_den {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    0<1-posRet a b i n:=by
  linarith [(posRet_bounds hd i n).2,hd i,abs_nonneg (b i)]

lemma rightRet_abs {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    |rightRet (pair a b) i n| ≤ posRet a b i n := by
  induction n generalizing i with
  | zero => simp [rightRet,posRet_zero]
  | succ n ih =>
    have E: rightRet (pair a b) (i+1) n ≤ posRet a b (i+1) n:=(le_abs_self _).trans (ih (i+1))
    have hden:0<1-rightRet (pair a b) (i+1) n:=by linarith [posRet_den hd (i+1) n]
    rw [rightRet,posRet_succ,abs_div,abs_of_pos hden]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (posRet_den hd (i+1) n) (by linarith)

lemma rightRet_den {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    0<1-rightRet (pair a b) i n:=by
  have E: rightRet (pair a b) i n ≤ posRet a b i n:=(le_abs_self _).trans (rightRet_abs hd i n)
  linarith [posRet_den hd i n]

lemma posRet_inc {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    posRet a b i n ≤ posRet a b i (n+1) := by
  induction n generalizing i with
  | zero => rw [posRet_zero]; exact (posRet_bounds hd i 1).1
  | succ n ih =>
    rw [posRet_succ a b i n,posRet_succ a b i (n+1)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (posRet_den hd (i+1) (n+1)) (by linarith [ih (i+1)])

lemma quotient_diff (p x y:ℝ) (hx:0<1-x) (hy:0<1-y) :
    p/(1-y)-p/(1-x)=p*(y-x)/((1-x)*(1-y)):=by
  field_simp [hx.ne',hy.ne']
  ring

/-- The signed increments are bounded by the positive comparison increments.
This is the finite algebraic substitute for first-return walk decompositions. -/
lemma return_inc {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    |rightRet (pair a b) i (n+1)-rightRet (pair a b) i n| ≤ 
      posRet a b i (n+1)-posRet a b i n := by
  induction n generalizing i with
  | zero =>
    simp [rightRet,posRet_zero,posRet_succ]
  | succ n ih =>
    let x:=rightRet (pair a b) (i+1) n
    let y:=rightRet (pair a b) (i+1) (n+1)
    let X:=posRet a b (i+1) n
    let Y:=posRet a b (i+1) (n+1)
    have hx:0<1-x:=rightRet_den hd _ _
    have hy:0<1-y:=rightRet_den hd _ _
    have hX:0<1-X:=posRet_den hd _ _
    have hY:0<1-Y:=posRet_den hd _ _
    have hxX:x ≤ X:=(le_abs_self _).trans (rightRet_abs hd _ _)
    have hyY:y ≤ Y:=(le_abs_self _).trans (rightRet_abs hd _ _)
    have hxy:|y-x| ≤ Y-X:=ih (i+1)
    have hXY:X ≤ Y:=posRet_inc hd _ _
    have hD:(1-X)*(1-Y) ≤ (1-x)*(1-y):=
      mul_le_mul (by linarith) (by linarith) hY.le hx.le
    change |pair a b i/(1-y)-pair a b i/(1-x)| ≤ |pair a b i|/(1-Y)-|pair a b i|/(1-X)
    rw [quotient_diff _ x y hx hy,quotient_diff _ X Y hX hY,abs_div,abs_mul,abs_of_pos (mul_pos hx hy)]
    calc
      _ ≤ |pair a b i| * (Y-X)/((1-x)*(1-y)):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) (mul_pos hx hy).le
      _ ≤ _:=div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hXY)) (mul_pos hX hY) hD

lemma pivot_right_pos {a b:ℕ→ℝ} (hd:∀ i,|a i|+|b i|<1) (i n:ℕ) :
    0<pivot a b i-rightRet (pair a b) i n:=by
  have E:leftRet a b i ≤ |b i|:=(le_abs_self _).trans (strict_left hd i)
  have F:rightRet (pair a b) i n ≤ |a i|:=(le_abs_self _).trans ((rightRet_abs hd i n).trans (posRet_bounds hd i n).2)
  unfold pivot
  linarith [hd i]
end
end Tridiag
