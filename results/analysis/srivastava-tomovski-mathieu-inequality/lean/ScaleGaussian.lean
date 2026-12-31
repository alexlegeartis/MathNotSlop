import GaussianPoly

namespace ST
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology Polynomial
noncomputable section

/-- Write b = sqrt t. The scaled derivative tower avoids fractional
powers in the Euler--Maclaurin calculation. -/
def fd (b : ℝ) (k : ℕ) (x : ℝ) : ℝ := b^k/b^3 * hd k (b*x)

theorem fd_hasDeriv {b : ℝ} (hb : 0<b) (k : ℕ) (x : ℝ) :
    HasDerivAt (fd b k) (fd b (k+1) x) x := by
  have hh := ((hd_hasDeriv k (b*x)).comp x ((hasDerivAt_id x).const_mul b)).const_mul (b^k/b^3)
  change HasDerivAt (fd b k) ((b^k/b^3)*(hd (k+1) (b*x)*(b*1))) x at hh
  have he : (b^k/b^3)*(hd (k+1) (b*x)*(b*1)) = fd b (k+1) x := by
    unfold fd
    rw [pow_succ]
    ring
  rwa [he] at hh

theorem fd_integrable {b : ℝ} (hb : 0<b) (k : ℕ) : IntegrableOn (fd b k) U := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (hd k) 0 hb).2 (by simpa [U] using (hd_integrable k).integrableOn (s:=U))
  exact hi.const_mul (b^k/b^3)

theorem fd_decay {b : ℝ} (hb : 0<b) (k : ℕ) : Tendsto (fd b k) atTop (𝓝 0) := by
  have hh := (hd_decay k).comp ((tendsto_const_mul_atTop_of_pos hb).2 tendsto_id)
  change Tendsto (fun x:ℝ=>b^k/b^3*hd k (b*x)) atTop (𝓝 0)
  simpa only [Function.comp_def,id_eq,mul_zero] using hh.const_mul (b^k/b^3)

/-- The integral of h vanishes exactly by its explicit Gaussian antiderivative. -/
theorem hd_integral_zero : (∫ x in U, hd 0 x)=0 := by
  let g := Pg (Polynomial.C (-1/2:ℝ)*X^4)
  have hg (x : ℝ) : HasDerivAt g (hd 0 x) x := by
    have hh := Pg_hasDeriv (Polynomial.C (-1/2:ℝ)*X^4) x
    have he : Pg (gd (Polynomial.C (-1/2:ℝ)*X^4)) x = hd 0 x := by
      rw [hd_zero]
      unfold Pg gd
      rw [derivative_mul,derivative_C,derivative_pow,derivative_X]
      simp only [zero_mul,zero_add,mul_one,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
      norm_num
      ring
    exact he ▸ hh
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun x _=>hg x)
    (hd_integrable 0).integrableOn (Pg_decay _)
  have hg0 : g 0=0 := by simp [g,Pg]
  simpa [U,hg0] using h

theorem fd_integral_zero {b : ℝ} (hb : 0<b) : (∫ x in U, fd b 0 x)=0 := by
  have hz : (∫ x in Ioi 0, hd 0 x)=0 := hd_integral_zero
  unfold fd U
  rw [integral_const_mul,integral_comp_mul_left_Ioi (hd 0) 0 hb,mul_zero,hz]
  simp

theorem fd_abs_integral {b : ℝ} (hb : 0<b) :
    (∫ x in U, |fd b 16 x|)=b^12*(∫ x in U, |hd 16 x|) := by
  have he : (fun x=>|fd b 16 x|) = fun x=>(b^16/b^3)*|hd 16 (b*x)| := by
    funext x
    unfold fd
    rw [abs_mul,abs_of_pos (by positivity)]
  rw [he,integral_const_mul]
  change (b^16/b^3)*(∫ x in Ioi 0, (fun y=>|hd 16 y|) (b*x)) = _
  rw [integral_comp_mul_left_Ioi (fun y=>|hd 16 y|) 0 hb,mul_zero,smul_eq_mul]
  field_simp [hb.ne']
  rfl

theorem fd0_formula {b : ℝ} (hb : 0<b) (x : ℝ) :
    fd b 0 x=x^3*(b^2*x^2-2)*Real.exp (-(b^2*x^2)) := by
  unfold fd
  rw [hd_zero,pow_zero,show (b*x)^2=b^2*x^2 by ring]
  field_simp [hb.ne']

theorem fd_summable {b : ℝ} (hb : 0<b) : Summable (fun n : ℕ=>fd b 0 (N n)) := by
  have ht := sq_pos_of_pos hb
  have he : (fun n : ℕ=>fd b 0 (N n))=fun n=>b^2*kpow 5 (b^2) n-2*kpow 3 (b^2) n := by
    funext n
    rw [fd0_formula hb]
    unfold kpow
    rw [show -(b^2*N n^2)=-(N n^2)*b^2 by ring]
    ring
  rw [he]
  exact ((kpow_summable 5 ht).mul_left _).sub ((kpow_summable 3 ht).mul_left _)

theorem fd_A2 {b : ℝ} (hb : 0<b) : A2 (b^2)=2*(∑' n : ℕ, fd b 0 (N n)) := by
  rw [A2_tsum (sq_pos_of_pos hb)]
  congr 1
  apply tsum_congr
  intro n
  rw [fd0_formula hb,show -(b^2*N n^2)=-(N n^2)*b^2 by ring]

end
end ST

