import Mathlib.Tactic
namespace QiScalar
theorem opposite {a b V : ℝ} (ha : a*(a^2-3*V)=0) (hb : b*(b^2-3*V)=0)
    (h : (a+b)*(a*b-V)=0) : a+b=0 := by
  rcases mul_eq_zero.mp h with r | r
  · exact r
  have e : V = a*b := by linarith
  subst V
  have ha' : a=0 := by
    by_contra hna
    have e1 := (mul_eq_zero.mp ha).resolve_left hna
    have e2 : a*(a-3*b)=0 := by linarith
    have e3 := (mul_eq_zero.mp e2).resolve_left hna
    have e4 : b^3=0 := by linear_combination -1/8 * hb - 3/8*b^2 * e3
    have : b=0 := by exact (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp e4
    apply hna; linarith
  subst a
  have h3 : b^3=0 := by linear_combination hb
  have hb0 : b = 0 := (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp h3
  simp [hb0]
theorem trap_affine {S : Set ℝ} {z F : ℝ → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → 2*(F y-F x)=(y-x)*(z x+z y))
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ m c : ℝ, ∀ x ∈ S, z x = m*x+c := by
  have ht : ∀ x ∈ S, ∀ y ∈ S, 2*(F y-F x)=(y-x)*(z x+z y) := by
    intro x hx y hy
    rcases lt_trichotomy x y with l|rfl|l
    · exact h x hx y hy l
    · simp
    · linear_combination -1 * h y hy x hx l
  refine ⟨(z b-z a)/(b-a),z a-(z b-z a)/(b-a)*a,?_⟩
  intro x hx
  have hn := sub_ne_zero.mpr hab.ne'
  field_simp
  linear_combination ht a ha b hb - ht a ha x hx - ht x hx b hb
end QiScalar
