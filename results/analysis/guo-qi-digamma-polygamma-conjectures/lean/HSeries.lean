import Series
open Set Filter Topology
namespace GuoQi
noncomputable section
set_option backward.isDefEq.respectTransparency false

def D (x : ℝ) : ℝ := ∑' n : ℕ, (term 1 n (x+1) - term 1 n 1)

def h (gamma x : ℝ) : ℝ := 1+gamma+(x^2-1)*R 2 x+D (x^2)

def h1 (x : ℝ) : ℝ := 2*x*(R 2 x - R 2 (x^2))-2*(x^2-1)*R 3 x

def h2 (x : ℝ) : ℝ := 2*(R 2 x - R 2 (x^2)-4*x*R 3 x+4*x^2*R 3 (x^2)+3*(x^2-1)*R 4 x)

lemma dDiff (n : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y => term 1 n (y+1)-term 1 n 1) (-term 2 n (x+1)) x := by
  have H := ((dTerm 1 n (x:=x+1) (by linarith)).comp x ((hasDerivAt_id' x).add_const 1)).sub_const (term 1 n 1)
  simpa [Function.comp_def] using H

lemma dD {x : ℝ} (hx : -1 < x) : HasDerivAt D (-R 2 x) x := by
  let a := (min x 0-1)/2
  have ha : -1 < a := by dsimp [a]; have := lt_min hx (by norm_num : (-1:ℝ)<0); linarith
  have hax : a < x := by dsimp [a]; have := min_le_left x 0; linarith
  have ha0 : a < 0 := by dsimp [a]; have := min_le_right x 0; linarith
  have sh := term_sum (by decide : 1 < 2) (x:=a+1) (by linarith)
  have H : HasDerivAt D (∑' n : ℕ, -term 2 n (x+1)) x := by
    unfold D
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n y => term 1 n (y+1)-term 1 n 1) (g' := fun n y => -term 2 n (y+1))
      (t := Ioi a) sh isOpen_Ioi (convex_Ioi _).isPreconnected ?_ ?_ (y₀ := 0) ha0 ?_ hax
    · intro n y hy; exact dDiff n (ha.trans hy)
    · intro n y hy
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (term_pos _ _ (by have := ha.trans hy; linarith : 0<y+1))]
      exact term_mono _ _ (by linarith) (by have : a < y := hy; linarith)
    · simp
  simpa [R,S,tsum_neg] using H

lemma dh (gamma : ℝ) {x : ℝ} (hx : -1 < x) : HasDerivAt (h gamma) (h1 x) x := by
  have A := ((hasDerivAt_id' x).pow 2).sub_const 1
  have B := dR (by decide : 1<2) hx
  have C := (dD (x:=x^2) (by nlinarith [sq_nonneg x])).comp x ((hasDerivAt_id' x).pow 2)
  have E := ((A.mul B).const_add (1+gamma)).add C
  have E' : HasDerivAt (h gamma) (2*x*R 2 x+(x^2-1)*(-2*R 3 x)+(-R 2 (x^2))*(2*x)) x := by
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Nat.reduceAdd] at E
    exact E
  convert E' using 1 <;> unfold h1 <;> ring

lemma dh1 {x : ℝ} (hx : -1 < x) : HasDerivAt h1 (h2 x) x := by
  have A := (hasDerivAt_id' x).const_mul 2
  have B := dR (by decide : 1<2) hx
  have C := (dR (by decide : 1<2) (x:=x^2) (by nlinarith [sq_nonneg x])).comp x ((hasDerivAt_id' x).pow 2)
  have D := (((hasDerivAt_id' x).pow 2).sub_const 1).const_mul 2
  have E := dR (by decide : 1<3) hx
  have H := (A.mul (B.sub C)).sub (D.mul E)
  have E' : HasDerivAt h1 (2*(R 2 x - R 2 (x^2))+2*x*(-2*R 3 x-(-2*R 3 (x^2))*(2*x))-(2*(2*x)*R 3 x+2*(x^2-1)*(-3*R 4 x))) x := by
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Nat.reduceAdd,Pi.sub_apply,Function.comp_apply] at H
    exact H
  convert E' using 1 <;> unfold h2 <;> ring

lemma h1_cont : ContinuousOn h1 (Ioi (-1)) := fun _ hx => (dh1 hx).continuousAt.continuousWithinAt

lemma h_cont (gamma : ℝ) : ContinuousOn (h gamma) (Ioi (-1)) := fun _ hx => (dh gamma hx).continuousAt.continuousWithinAt

def hTerm (n x : ℝ) : ℝ := (n^2-2*n*x-3)/(n+x)^4+(3*x^2-n)/(n+x^2)^3

def hTermNat (x : ℝ) (n : ℕ) : ℝ := hTerm ((n:ℝ)+1) x

lemma hTerm_eq (n : ℕ) {x : ℝ} (hx : -1 < x) : hTermNat x n =
    term 2 n (x+1)-term 2 n (x^2+1)-4*x*term 3 n (x+1)+4*x^2*term 3 n (x^2+1)+3*(x^2-1)*term 4 n (x+1) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : 0 < (n:ℝ)+1+x := by linarith
  have h2 : 0 < (n:ℝ)+1+x^2 := by positivity
  unfold hTermNat hTerm term
  rw [show (n:ℝ)+(x+1)=(n:ℝ)+1+x by ring, show (n:ℝ)+(x^2+1)=(n:ℝ)+1+x^2 by ring]
  field_simp [h1.ne',h2.ne'] <;> ring

lemma hTerm_sum {x : ℝ} (hx : -1 < x) : Summable (hTermNat x) := by
  change Summable (fun n => hTermNat x n)
  simp_rw [hTerm_eq _ hx]
  exact ((((term_sum (by decide : 1<2) (x:=x+1) (by linarith)).sub
    (term_sum (by decide : 1<2) (x:=x^2+1) (by positivity))).sub
    ((term_sum (by decide : 1<3) (x:=x+1) (by linarith)).mul_left (4*x))).add
    ((term_sum (by decide : 1<3) (x:=x^2+1) (by positivity)).mul_left (4*x^2))).add
    ((term_sum (by decide : 1<4) (x:=x+1) (by linarith)).mul_left (3*(x^2-1)))

lemma h2_sum {x : ℝ} (hx : -1 < x) : h2 x = 2*∑' n, hTermNat x n := by
  simp_rw [hTerm_eq _ hx]
  have A := term_sum (by decide : 1<2) (x:=x+1) (by linarith)
  have B := term_sum (by decide : 1<2) (x:=x^2+1) (by positivity)
  have C := (term_sum (by decide : 1<3) (x:=x+1) (by linarith)).mul_left (4*x)
  have E := (term_sum (by decide : 1<3) (x:=x^2+1) (by positivity)).mul_left (4*x^2)
  have F := (term_sum (by decide : 1<4) (x:=x+1) (by linarith)).mul_left (3*(x^2-1))
  rw [((A.sub B).sub C |>.add E).tsum_add F, ((A.sub B).sub C).tsum_add E, (A.sub B).tsum_sub C, A.tsum_sub B]
  simp [h2,R,S,tsum_mul_left]

end
end GuoQi
