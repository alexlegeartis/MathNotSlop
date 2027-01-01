import Base
namespace Larman
noncomputable section
def ustar : V := (1,0,1,0)
def sec (s y z : ℝ) : V := (s,y,1/4-s,z)
def WW (s y : ℝ) : ℝ := 1-(s^2+y^2)-(1/4-s)^2-(s^2+y^2)^2
lemma sec_plane (s y z : ℝ) : dot (sec s y z) ustar = 1/4 := by simp [sec,dot,ustar]
lemma sec_F (s y z : ℝ) : F (sec s y z) = 1-WW s y+z^2 := by simp [sec,F,a,b,WW] <;> ring <;> simp
lemma ww_y (t : ℝ) : WW 0 t = 15/16-t^2-t^4 := by unfold WW <;> ring <;> simp
lemma ww_pos_y {t : ℝ} (ht : |t| < 1/2) : 0 < WW 0 t := by
  rw [ww_y]
  have h : t^2 < 1/4 := by have H := abs_lt.mp ht; nlinarith
  have H := mul_self_lt_mul_self (sq_nonneg t) h
  nlinarith
lemma ww_pos_s {t : ℝ} (ht : |t| < 1/2) : 0 < WW t 0 := by
  have hh := abs_lt.mp ht
  have h : t^2 < 1/4 := by nlinarith
  have H := mul_self_lt_mul_self (sq_nonneg t) h
  have h2 : (1/4-t)^2 < (3/4:ℝ)^2 := by nlinarith
  unfold WW
  norm_num
  nlinarith

lemma refl_cont (n : V) (k : ℝ) : Continuous (refl n k) := by
  unfold refl dot
  fun_prop

lemma boundary_image {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k)
    {s y z : ℝ} (hz : z^2 = WW s y) (hz0 : z ≠ 0) :
    F (refl n k (sec s y z)) = 1 := by
  have hX (r : ℝ) : dot (sec s y (r*z)) ustar = 1/4 := sec_plane _ _ _
  have hmem : sec s y z ∈ K := by
    change F (sec s y z) ≤ 1
    rw [sec_F,hz]
    linarith
  have him := (h.2.2 _ (sec_plane _ _ _)).mp hmem
  change F (refl n k (sec s y z)) ≤ 1 at him
  apply le_antisymm him
  by_contra! hlt
  let G : ℝ → ℝ := fun r => F (refl n k (sec s y (r*z)))
  have hG : Continuous G := by
    apply F_cont.comp ((refl_cont n k).comp ?_)
    unfold sec
    fun_prop
  have h1 : G 1 < 1 := by simpa [G] using hlt
  have hopen := (isOpen_lt hG continuous_const).mem_nhds h1
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hopen
  let r := 1+e/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hb : r ∈ Metric.ball (1:ℝ) e := by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [r]
    have h' : (1+e/2:ℝ)-1=e/2 := by ring
    rw [h',abs_of_pos (by linarith : 0 < e/2)]
    linarith
  have hGin : G r < 1 := hball hb
  have h1out : 1 < F (sec s y (r*z)) := by
    rw [sec_F,← hz,mul_pow]
    have H1 : 0 < r^2-1 := by nlinarith
    have H2 : 0 < z^2 := sq_pos_of_ne_zero hz0
    nlinarith [mul_pos H1 H2]
  have hRmem : refl n k (sec s y (r*z)) ∈ K := le_of_lt hGin
  have hh := (h.2.2 _ (hX r)).mpr hRmem
  exact (not_le_of_gt h1out) hh

def coordF (s y z : ℝ) : ℝ := s^2+y^2+(1/4-s)^2+z^2+(s^2+y^2)^2-1
lemma coordF_eq (s y z : ℝ) : coordF s y z = F (sec s y z)-1 := by simp [coordF,F,a,b,sec] <;> ring <;> simp
lemma reflected_sec {n : V} {k s y z : ℝ} (h : dot n ustar = 0) :
    refl n k (sec s y z) =
    sec (s-2*(2*n.1*s+n.2.1*y+n.2.2.2*z-n.1/4-k)*n.1)
        (y-2*(2*n.1*s+n.2.1*y+n.2.2.2*z-n.1/4-k)*n.2.1)
        (z-2*(2*n.1*s+n.2.1*y+n.2.2.2*z-n.1/4-k)*n.2.2.2) := by
  have hc : n.2.2.1 = -n.1 := by simp [dot,ustar] at h; linarith
  apply Prod.ext
  · simp [refl,sec,dot,hc,smul_eq_mul] <;> ring <;> simp
  · apply Prod.ext
    · simp [refl,sec,dot,hc,smul_eq_mul] <;> ring <;> simp
    · apply Prod.ext <;> simp [refl,sec,dot,hc,smul_eq_mul] <;> ring <;> simp

end
end Larman
