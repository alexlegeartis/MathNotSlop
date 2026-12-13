import Depth
namespace OSP.Kuperberg

theorem parallel_average (s a c u v : ℝ) :
    (((1+a+s*u)*(1+c-s*v))/(1+s^2)+((1+a-s*u)*(1+c+s*v))/(1+s^2))/2 =
    ((1+a)*(1+c)-s^2*u*v)/(1+s^2) := by
  field_simp [show 1+s^2 ≠ 0 by positivity]
  <;> ring

noncomputable def cornerArea (s p q A B : ℝ) := (2*A*B+s*q*A^2-s*p*B^2)/(2*(1+p*q))

theorem adjacent_average {p q a c α β : ℝ} (hp : 0≤p) (hq : 0≤q) :
    (cornerArea 1 p q (1+p*α+a) (1-q*β+c)+
      cornerArea (-1) p q (1-p*α+a) (1+q*β+c))/2 =
    ((1+a)*(1+c)+p*q*((1+a)*α+(1+c)*β-α*β))/(1+p*q) := by
  unfold cornerArea
  field_simp [show 1+p*q ≠ 0 by positivity]
  <;> ring

theorem adjacent_upper {p q a c α β : ℝ} (hp : 0≤p) (hq : 0≤q) (ha : 0≤a) (hc : 0≤c)
    (hα : α≤1/2+δ) (hβ : β≤1/2+δ) :
    (cornerArea 1 p q (1+p*α+a) (1-q*β+c)+
      cornerArea (-1) p q (1-p*α+a) (1+q*β+c))/2 ≤
    1-(p*q/(1+p*q))*(1/2-δ)^2+a+c+a*c := by
  rw [adjacent_average hp hq]
  have den : 0<1+p*q := by positivity
  apply (div_le_iff₀ den).2
  have E : ((1+a)*(1+c) - ((1+a)*α+(1+c)*β-α*β)) ≥ (1/2-δ)^2 := by
    have e1 : 1/2-δ≤1+a-β := by linarith
    have e2 : 1/2-δ≤1+c-α := by linarith
    have h0 : 0≤1/2-δ := by norm_num [δ]
    have m := mul_le_mul e1 e2 h0 (h0.trans e1)
    nlinarith only [m]
  have pp := mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr E)
  field_simp [den.ne']
  nlinarith only [pp, mul_pos den den]

#print axioms adjacent_average
#print axioms adjacent_upper
end OSP.Kuperberg
