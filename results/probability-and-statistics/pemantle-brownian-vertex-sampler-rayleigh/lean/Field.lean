import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace FieldWitness
open Real
lemma negative {a c d : ℝ} (ha : 0≤a) (hc : 0≤c) (hd : 0<d)
    (h : 4*a*c < d^2) : ∃ z : ℝ, 0<z ∧ a*z^2-d*z+c < 0 := by
  rcases eq_or_lt_of_le ha with e|p
  · subst a
    refine ⟨(c+1)/d,by positivity,?_⟩
    rw [mul_div_cancel₀ _ hd.ne']
    <;> linarith
  · refine ⟨d/(2*a),by positivity,?_⟩
    field_simp
    <;> nlinarith
lemma pair14 {p12 p13 p14 p23 p24 p34 : ℝ}
    (h12 : 0≤p12) (h13 : 0≤p13) (h24 : 0≤p24) (h34 : 0≤p34)
    (h : √(p12*p34)+√(p13*p24)<√(p14*p23)) :
    ∃ z : ℝ, 0<z ∧
      (p12*z+p13)*(p24*z+p34)-p14*p23*z < 0 := by
  let a := p12*p34
  let b := p13*p24
  let c := p14*p23
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  change √a+√b<√c at h
  have s := (lt_sqrt (by positivity : 0 ≤ √a+√b)).mp h
  have g : 2*√a*√b < c-a-b := by nlinarith [sq_sqrt ha,sq_sqrt hb]
  have gp : 0≤2*√a*√b := by positivity
  have e : (2*√a*√b)^2 = 4*(p12*p24)*(p13*p34) := by
    rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb]
    unfold a b; ring
  obtain ⟨z,hz,hr⟩ := negative (mul_nonneg h12 h24) (mul_nonneg h13 h34)
    (gp.trans_lt g) (by rw [← e]; exact pow_lt_pow_left₀ g gp (by decide))
  refine ⟨z,hz,?_⟩
  unfold a b c at hr
  linarith
end FieldWitness
