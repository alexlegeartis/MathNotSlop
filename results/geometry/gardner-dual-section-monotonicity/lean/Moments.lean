import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace GardnerSection

noncomputable def U (n : ℝ) : ℝ :=
  24*(n-1)*(n+1)/(n*(n+2)^2*(n+4)^2*(n+6))
noncomputable def m1 (n j : ℝ) := j/n
noncomputable def m2 (n j : ℝ) := j*(j+2)/(n*(n+2))
noncomputable def m3 (n j : ℝ) := j*(j+2)*(j+4)/(n*(n+2)*(n+4))
noncomputable def m4 (n j : ℝ) := j*(j+2)*(j+4)*(j+6)/(n*(n+2)*(n+4)*(n+6))
noncomputable def cA (j : ℝ) : ℝ := 3/(j+2)
noncomputable def cB (n : ℝ) : ℝ := -6/(n+4)
noncomputable def cC (n j : ℝ) : ℝ := 3*j/((n+2)*(n+4))
noncomputable def sqmom (n j : ℝ) : ℝ :=
  let a := cA j
  let b := cB n
  let c := cC n j
  a^2*m4 n j + 2*a*b*m3 n j + (b^2+2*a*c)*m2 n j + 2*b*c*m1 n j+c^2

noncomputable def rat (n j : ℝ) : ℝ :=
  3*(n-j)*(n-j+2)/((j+2)*(n-1)*(n+1))

theorem sqmom_formula {n j : ℝ} (hn : 1 < n) (hj : 0 < j) :
    sqmom n j = j * U n * rat n j := by
  have hn0 : n ≠ 0 := by positivity
  have hn1 : n-1 ≠ 0 := ne_of_gt (by linarith)
  have hn2 : n+1 ≠ 0 := by positivity
  have hn3 : n+2 ≠ 0 := by positivity
  have hn4 : n+4 ≠ 0 := by positivity
  have hn6 : n+6 ≠ 0 := by positivity
  have hj2 : j+2 ≠ 0 := by positivity
  unfold sqmom U rat cA cB cC m1 m2 m3 m4
  field_simp [hn0,hn1,hn2,hn3,hn4,hn6,hj2]
  ring

theorem sphere_moment {n : ℝ} (hn : 1 < n) : sqmom n 1 = U n := by
  rw [sqmom_formula hn (by norm_num)]
  have he : rat n 1 = 1 := by
    have h1 : n-1 ≠ 0 := ne_of_gt (by linarith)
    have h2 : n+1 ≠ 0 := by positivity
    unfold rat
    field_simp [h1,h2]
    ring
  simp [he]

noncomputable def sectionCoeff (n j r : ℝ) : ℝ :=
  (j-1)/2 * U n + (r-1)/(2*j)*sqmom n j

theorem difference_formula {n m k r : ℝ} (hn : 1 < n) (hm : 0 < m) (hk : 0 < k) :
    sectionCoeff n k r - sectionCoeff n m r =
      (k-m)*U n/2 * (1 - 3*(r-1)/(n^2-1)*((n+2)*(n+4)/((m+2)*(k+2))-1)) := by
  have n1 : n-1 ≠ 0 := ne_of_gt (by linarith)
  have n2 : n+1 ≠ 0 := by positivity
  have n3 : n^2-1 ≠ 0 := by rw [show n^2-1=(n-1)*(n+1) by ring]; exact mul_ne_zero n1 n2
  have hM : m+2 ≠ 0 := by positivity
  have hK : k+2 ≠ 0 := by positivity
  simp only [sectionCoeff, sqmom_formula hn hm, sqmom_formula hn hk, rat]
  rw [show n^2-1=(n-1)*(n+1) by ring]
  field_simp [hm.ne',hk.ne',n1,n2,n3,hM,hK]
  ring

theorem negative_difference {n m k r : ℝ} (hn : 1 < n) (hm : 0 < m) (hmk : m < k)
    (test : n^2-1 < 3*(r-1)*((n+2)*(n+4)/((m+2)*(k+2))-1)) :
    sectionCoeff n k r < sectionCoeff n m r := by
  have hd : 0 < n^2-1 := by
    rw [show n^2-1=(n-1)*(n+1) by ring]
    exact mul_pos (by linarith) (by positivity)
  have h : 1 < 3*(r-1)*((n+2)*(n+4)/((m+2)*(k+2))-1)/(n^2-1) :=
    (lt_div_iff₀ hd).mpr (by simpa using test)
  rw [show 3*(r-1)*((n+2)*(n+4)/((m+2)*(k+2))-1)/(n^2-1) =
    3*(r-1)/(n^2-1)*((n+2)*(n+4)/((m+2)*(k+2))-1) by ring] at h
  have hn1 : 0 < n-1 := by linarith
  have hu : 0 < U n := by unfold U; positivity
  have hdiff : 0 < k-m := sub_pos.mpr hmk
  have hh : 0 < (k-m)*U n/2 := by positivity
  apply sub_lt_zero.mp
  rw [difference_formula hn hm (hm.trans hmk)]
  exact mul_neg_of_pos_of_neg hh (by linarith)

theorem five_difference : sectionCoeff 5 3 5 - sectionCoeff 5 2 5 = -4/40425 := by
  rw [difference_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num [U]

#print axioms sphere_moment
#print axioms five_difference
end GardnerSection
