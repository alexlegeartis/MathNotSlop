import Base
open scoped BigOperators
namespace Borsuk8

noncomputable def phase (z : ℂ) (k : I) : ℝ :=
  if k=0 then z.re else if k=1 then (-z.re+Real.sqrt 3*z.im)/2 else (-z.re-Real.sqrt 3*z.im)/2

theorem phase0 (z : ℂ) : phase z 0 = z.re := by simp [phase]
theorem phase1 (z : ℂ) : phase z 1 = (-z.re+Real.sqrt 3*z.im)/2 := by simp [phase]
theorem phase2 (z : ℂ) : phase z 2 = (-z.re-Real.sqrt 3*z.im)/2 := by
  simp [phase,show (2:I)≠0 by decide,show (2:I)≠1 by decide]

theorem re_cube (z : ℂ) : (z^3).re = z.re^3 - 3*z.re*z.im^2 := by
  simp [pow_succ,Complex.mul_re,Complex.mul_im]
  ring

theorem phase_prod (z : ℂ) :
    (‖z‖/2-phase z 0)*(‖z‖/2-phase z 1)*(‖z‖/2-phase z 2) =
      -(‖z‖^3+(z^3).re)/4 := by
  have hrs : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [phase0,phase1,phase2,re_cube]
  linear_combination (3*‖z‖/8)*hrs - ((‖z‖-2*z.re)*z.im^2/8)*h3

theorem re_cube_ge (z : ℂ) : -(‖z‖^3) ≤ (z^3).re := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (z^3))).1
  rwa [norm_pow] at h

theorem phase_max (z : ℂ) : ∃ k : I, ‖z‖/2 ≤ phase z k := by
  by_contra! h
  have h0 := sub_pos.mpr (h 0)
  have h1 := sub_pos.mpr (h 1)
  have h2 := sub_pos.mpr (h 2)
  have hp := mul_pos (mul_pos h0 h1) h2
  rw [phase_prod] at hp
  linarith [re_cube_ge z]

theorem phase_equality (z : ℂ) (h : ∀ k : I, phase z k ≤ ‖z‖/2) :
    z^3 = -(‖z‖^3 : ℝ) := by
  have h0 := sub_nonneg.mpr (h 0)
  have h1 := sub_nonneg.mpr (h 1)
  have h2 := sub_nonneg.mpr (h 2)
  have hp := mul_nonneg (mul_nonneg h0 h1) h2
  rw [phase_prod] at hp
  have hre : (z^3).re = -(‖z‖^3) := by linarith [re_cube_ge z]
  have hnorm := Complex.sq_norm (z^3)
  rw [norm_pow,Complex.normSq_apply,hre] at hnorm
  have him : (z^3).im = 0 := by nlinarith [_root_.sq_nonneg ((z^3).im)]
  apply Complex.ext
  · simpa only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.neg_re] using hre
  · simpa only [← Complex.ofReal_pow,Complex.ofReal_im,Complex.neg_im,neg_zero] using him

noncomputable def root (k : I) : ℂ :=
  if k=0 then 1 else if k=1 then ⟨-1/2,-Real.sqrt 3/2⟩ else ⟨-1/2,Real.sqrt 3/2⟩

theorem root0 : root 0 = 1 := by simp [root]
theorem root1 : root 1 = ⟨-1/2,-Real.sqrt 3/2⟩ := by simp [root]
theorem root2 : root 2 = ⟨-1/2,Real.sqrt 3/2⟩ := by
  simp [root,show (2:I)≠0 by decide,show (2:I)≠1 by decide]

theorem root_norm (k : I) : Complex.normSq (root k) = 1 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k
  · change Complex.normSq (root 0)=1
    rw [root0]; simp
  · change Complex.normSq (root 1)=1
    rw [root1,Complex.normSq_mk]
    nlinarith
  · change Complex.normSq (root 2)=1
    rw [root2,Complex.normSq_mk]
    nlinarith

theorem phase_root (z : ℂ) (k : I) : (z*root k).re = phase z k := by
  fin_cases k
  · change (z*root 0).re = phase z 0
    rw [root0,phase0,mul_one]
  · change (z*root 1).re = phase z 1
    rw [root1,phase1,Complex.mul_re]
    dsimp; ring
  · change (z*root 2).re = phase z 2
    rw [root2,phase2,Complex.mul_re]
    dsimp; ring

def nxt (j : I) : I := j+1
def nxt2 (j : I) : I := nxt (nxt j)
theorem nxt0 : nxt 0=1 := by decide
theorem nxt1 : nxt 1=2 := by decide
theorem nxt2_eq : nxt 2=0 := by decide
theorem nxt_cycle (j : I) : nxt (nxt2 j)=j := by fin_cases j <;> decide
theorem nxt_ne (j : I) : nxt j ≠ j := by fin_cases j <;> decide

noncomputable def pairZ (u : Vec) (j : I) : ℂ := u j*star (u (nxt j))
noncomputable def bank (r : ℝ) (u : Vec) (j k : I) : ℝ :=
  ‖u j‖^2+r^2*‖u (nxt j)‖^2+2*r*phase (pairZ u j) k

theorem pairZ_norm (u : Vec) (j : I) : ‖pairZ u j‖ = ‖u j‖*‖u (nxt j)‖ := by
  simp [pairZ]

theorem bank_normsq (r : ℝ) (u : Vec) (j k : I) :
    bank r u j k = Complex.normSq (u j+(r:ℂ)*u (nxt j)*star (root k)) := by
  rw [bank,Complex.normSq_add,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,
    normSq_star,root_norm,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← phase_root]
  have e : u j*star ((r:ℂ)*u (nxt j)*star (root k)) =
      (r:ℂ)*(pairZ u j*root k) := by
    simp [pairZ]
    ring
  change _ = ‖u j‖ ^ 2 + r*r*‖u (nxt j)‖^2*1 + 2*(u j*star ((r:ℂ)*u (nxt j)*star (root k))).re
  rw [e]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem norm_sum {u : Vec} (hu : unit u) : ‖u 0‖^2+‖u 1‖^2+‖u 2‖^2=1 := by
  simpa [unit,ns,Fin.sum_univ_three,Complex.normSq_eq_norm_sq,add_assoc] using hu

theorem bank_max (r : ℝ) (hr : 0 ≤ r) (u : Vec) (j : I) :
    ∃ k : I, ‖u j‖^2+r^2*‖u (nxt j)‖^2+r*‖u j‖*‖u (nxt j)‖ ≤ bank r u j k := by
  obtain ⟨k,hk⟩ := phase_max (pairZ u j)
  rw [pairZ_norm] at hk
  refine ⟨k,?_⟩
  unfold bank
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0≤2*r by linarith)]

end Borsuk8
