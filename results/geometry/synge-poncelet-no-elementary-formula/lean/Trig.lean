import Base
namespace Synge
noncomputable section
lemma g_shift (n : ℕ) (w : ℂ) : g (x n+w)=gp w := by
  obtain ⟨k,hk⟩ := x_eq n
  have he : theta+(x n+w)=(w-(Real.pi:ℂ)/2)+(↑(2*k+1):ℂ)*(2*(Real.pi:ℂ)) := by
    rw [theta,hk]; push_cast; ring
  unfold g gp
  rw [he,Complex.sin_add_nat_mul_two_pi,Complex.cos_add_nat_mul_two_pi,
    Complex.sin_sub_pi_div_two,Complex.cos_sub_pi_div_two]
  ring
lemma H_shift (n : ℕ) (w : ℂ) : H (x n+w)=hp w := by
  obtain ⟨k,hk⟩ := x_eq n
  have he : x n+w-(Real.pi:ℂ)/3=(w+(Real.pi:ℂ))+(↑(2*k):ℂ)*(2*(Real.pi:ℂ)) := by
    rw [hk]; push_cast; ring
  unfold H hp
  rw [he,Complex.sin_add_nat_mul_two_pi,Complex.cos_add_nat_mul_two_pi,
    Complex.sin_add_pi,Complex.cos_add_pi]
  ring
lemma g_negshift (n : ℕ) (w : ℂ) : g (-2*x n+w)=gp w := by
  obtain ⟨k,hk⟩ := x_eq n
  have he : theta+(-2*x n+w)=(w-(Real.pi:ℂ)/2)-(↑(4*k+1):ℂ)*(2*(Real.pi:ℂ)) := by
    rw [theta,hk]; push_cast; ring
  unfold g gp
  rw [he,Complex.sin_sub_nat_mul_two_pi,Complex.cos_sub_nat_mul_two_pi,
    Complex.sin_sub_pi_div_two,Complex.cos_sub_pi_div_two]
  ring
lemma gp_neg (w : ℂ) : gp (-w) = - gp w := by
  unfold gp
  rw [Complex.sin_neg,Complex.cos_neg,neg_pow]
  norm_num
  ring
lemma B_shift0 (n : ℕ) (w : ℂ) :
    B (x n+w)=(x n+w)*(4*gp (4*w)+2*gp (2*w)-4*hp (4*w)+hp w) := by
  unfold B
  rw [show 4*(x n+w)=x (n+1)+4*w by rw [x_succ]; ring,
    show -2*(x n+w)=-2*x n+(-2*w) by ring,
    g_shift,g_negshift,H_shift,H_shift]
  rw [show (-2:ℂ)*w= -(2*w) by ring,gp_neg]
  ring
lemma cos4 (w : ℂ) :
    Complex.cos (4*w)=8*Complex.cos w^4-8*Complex.cos w^2+1 := by
  rw [show (4:ℂ)*w=2*(2*w) by ring,Complex.cos_two_mul,Complex.cos_two_mul]
  ring
lemma sin4 (w : ℂ) :
    Complex.sin (4*w)=4*Complex.sin w*Complex.cos w*(2*Complex.cos w^2-1) := by
  rw [show (4:ℂ)*w=2*(2*w) by ring,Complex.sin_two_mul,Complex.sin_two_mul,Complex.cos_two_mul]
  ring
lemma alg_F (c : ℂ) (h1 : c ≠ 0) (h2 : 2*c^2-1 ≠ 0)
    (h4 : 8*c^4-8*c^2+1 ≠ 0) :
    4*((8*c^4-8*c^2+1+1)^2/(2*(8*c^4-8*c^2+1)*(4*c*(2*c^2-1))^3))+
      2*((2*(2*c^2-1)+1)/(2*(2*c^2-1)*(2*c)^3))-c/2=(1-c^2)*J c := by
  unfold J
  generalize he2 : 2*c^2-1=u at h2 ⊢
  generalize he4 : 8*c^4-8*c^2+1=v at h4 ⊢
  field_simp [h1,h2,h4]
  rw [← he2,← he4]
  ring
lemma local_alg (s c : ℂ) (hs : s ≠ 0) (h1 : c ≠ 0) (h2 : 2*c^2-1 ≠ 0)
    (h4 : 8*c^4-8*c^2+1 ≠ 0) (hsc : s^2+c^2=1) :
    4*((2*(8*c^4-8*c^2+1)+1)/(2*(8*c^4-8*c^2+1)*(4*s*c*(2*c^2-1))^3))+
      2*((2*(2*c^2-1)+1)/(2*(2*c^2-1)*(2*s*c)^3))-
      4*(-(8*c^4-8*c^2+1)/(2*(4*s*c*(2*c^2-1))^3))+
      (-c/(2*s^3))=J c/s := by
  calc
    _ = (4*((8*c^4-8*c^2+1+1)^2/(2*(8*c^4-8*c^2+1)*(4*c*(2*c^2-1))^3))+
      2*((2*(2*c^2-1)+1)/(2*(2*c^2-1)*(2*c)^3))-c/2)/s^3 := by
        generalize he2 : 2*c^2-1=u at h2 ⊢
        generalize he4 : 8*c^4-8*c^2+1=v at h4 ⊢
        field_simp [hs,h1,h2,h4]
        ring
    _ = (1-c^2)*J c/s^3 := by rw [alg_F c h1 h2 h4]
    _ = J c/s := by
      rw [← show s^2=1-c^2 by linear_combination hsc]
      field_simp [hs]
      <;> ring
lemma B_local (n : ℕ) (w : ℂ) (hs : Complex.sin w ≠ 0)
    (hc : Complex.cos w ≠ 0) (h2 : 2*Complex.cos w^2-1 ≠ 0)
    (h4 : 8*Complex.cos w^4-8*Complex.cos w^2+1 ≠ 0) :
    B (x n+w)=(x n+w)*J (Complex.cos w)/Complex.sin w := by
  rw [B_shift0]
  have h := local_alg (Complex.sin w) (Complex.cos w) hs hc h2 h4
    (Complex.sin_sq_add_cos_sq w)
  unfold gp hp
  rw [sin4,cos4,Complex.sin_two_mul,Complex.cos_two_mul]
  rw [h]
  ring
end
end Synge
