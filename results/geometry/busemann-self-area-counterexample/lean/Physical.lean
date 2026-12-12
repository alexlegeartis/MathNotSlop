import Geometry

namespace BusemannCertificate
open Set intervalIntegral

noncomputable def normalZ (r d x : ℝ) : ℝ :=
  (r*x-(1-x^2)*d) / Real.sqrt (r^2+(1-x^2)*d^2)

def cosMom : List ℚ := [1,1/2,3/8,5/16,35/128,63/256,231/1024]
def sqCoeffs : QPoly := (powP R 2).take 13

theorem sqCoeffs_len : sqCoeffs.length ≤ 13 := by decide

private theorem eval_append_zero (x : ℝ) (a b : List ℝ)
    (hb : ∀ t ∈ b, t = 0) : eval x (a++b) = eval x a := by
  induction a with
  | nil =>
    simp only [List.nil_append,eval]
    induction b with
    | nil => rfl
    | cons hd tl ih =>
      rw [eval, hb _ (List.mem_cons_self ..), ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))]
      ring
  | cons hd tl ih => simp [eval,ih]

theorem square_radius (x : ℝ) : (value R x)^2 = value sqCoeffs x := by
  rw [← value_pow]
  unfold sqCoeffs
  have H : ((powP R 2).drop 13).all (· == 0) = true := by native_decide
  let a := (powP R 2).take 13
  let b := (powP R 2).drop 13
  have e : a ++ b = powP R 2 := List.take_append_drop _ _
  conv_lhs => rw [← e]
  unfold value castList
  rw [List.map_append]
  apply eval_append_zero
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  have hh : (q == 0) = true := List.all_eq_true.mp H q hq
  simp at hh
  simp [hh]

theorem coeff_restrict (j : Nat) (hj : j < 7) :
    coeff j = sqCoeffs[2*j]?.getD 0 * cosMom[j]?.getD 0 := by
  unfold coeff sqCoeffs cosMom
  rw [List.getElem?_take]
  have h : 2*j < 13 := by omega
  simp [h]

theorem normal_square (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    normalZ (value R x) (value R₁ x) x ^ 2 = normalSquare x := by
  unfold normalZ normalSquare
  rw [← G_value,← U_value,div_pow, Real.sq_sqrt (Upos x hx).le]

theorem normal_in (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    normalZ (value R x) (value R₁ x) x ∈ Icc (-1:ℝ) 1 := by
  have hu := Upos x hx
  have hw : 0 ≤ value W x := by
    rw [W_value]
    apply mul_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1+x)]
  have he := normal_identity (value R x) (value R₁ x) x
  rw [← G_value,← U_value,← W_value] at he
  have Q : normalSquare x ≤ 1 := by
    unfold normalSquare
    apply (div_le_iff₀ hu).mpr
    linarith
  rw [← normal_square x hx] at Q
  constructor <;> nlinarith

end BusemannCertificate
#print axioms BusemannCertificate.normal_in
