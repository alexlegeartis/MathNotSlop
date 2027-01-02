import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Complex Filter Topology
namespace FieldWitness
lemma perturb (P Q : ℝ → ℂ) (hp : Continuous P) (hq : Continuous Q)
    (h : (P 0).im*(Q 0).re < (P 0).re*(Q 0).im) :
    ∃ t : ℝ, 0<t ∧ ∃ w : ℂ, 0<w.im ∧ P t + Q t*w=0 := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), (P t).im*(Q t).re < (P t).re*(Q t).im :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt ((continuous_im.comp hp).mul (continuous_re.comp hq)) ((continuous_re.comp hp).mul (continuous_im.comp hq))).mem_nhds h)
  obtain ⟨t,hg,ht⟩ := (he.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin)).exists
  have hn : Q t ≠ 0 := by intro e; simp [e] at hg
  refine ⟨t,ht,-(P t/Q t),?_,?_⟩
  · rw [neg_im,div_im,← sub_div,neg_pos]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hg) (normSq_pos.mpr hn)
  · rw [mul_neg,mul_div_cancel₀ _ hn,add_neg_cancel]
lemma complex_witness {a b c d e f s : ℝ}
    (h : (a*s+b)*(e*s+f)-c*d*s < 0) :
    ∃ u v w : ℂ, 0<u.im ∧ 0<v.im ∧ 0<w.im ∧
      a*I*u + b*I*v + c*I*w + d*u*v + e*u*w + f*v*w = 0 := by
  let U := fun t : ℝ => (s:ℂ)+t*I
  let V := fun t : ℝ => (1:ℂ)+t*I
  let P := fun t => a*I*U t+b*I*V t+d*U t*V t
  let Q := fun t => c*I+e*U t+f*V t
  have hd : (P 0).im*(Q 0).re < (P 0).re*(Q 0).im := by
    simp [P,Q,U,V]
    <;> linarith
  obtain ⟨t,ht,w,hw,he⟩ := perturb P Q (by unfold P U V; fun_prop)
    (by unfold Q U V; fun_prop) hd
  refine ⟨U t,V t,w,by simpa [U] using ht,by simpa [V] using ht,hw,?_⟩
  unfold P Q at he
  linear_combination he
end FieldWitness
