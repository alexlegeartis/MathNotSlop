import Mathlib.Tactic.Module
import Triangle
import Ellipse
namespace Langi.Data
noncomputable section
def B (a b c : ℝ) (x y : V) := a*x.1*y.1 + b*(x.1*y.2+x.2*y.1)+c*x.2*y.2
variable (D : Data) {a b c : ℝ}
lemma polar (H : ∀ x, D.F x ^ 2 = PlanarJohn.quad a b c x) (x y : V) :
    B a b c x y = D.F x * dot (D.g x) y := by
  let d := B a b c x y - D.F x * dot (D.g x) y
  have aux (t : ℝ) : 0 ≤ 2*t*d + t^2*(D.F y)^2 := by
    have he : D.F (x + t • y)^2 = D.F x^2 + 2*t*B a b c x y + t^2*D.F y^2 := by
      rw [H,H,H]
      simp [B,PlanarJohn.quad]
      <;> ring
    have hs := D.support_abs x (x+t • y)
    rw [dot_add,D.self,dot_smul] at hs
    have hq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,he] at hq
    unfold d
    nlinarith [sq_nonneg (t*dot (D.g x) y)]
  have h := aux (-d/(D.F y^2+1))
  have hp : 0 < D.F y^2+1 := by positivity
  field_simp at h
  have hz : d = 0 := by nlinarith [sq_nonneg d, sq_nonneg (d*D.F y)]
  exact sub_eq_zero.mp hz

lemma pair_bounce (H : ∀ x, D.F x ^ 2 = PlanarJohn.quad a b c x)
    (d z : V) (hd : d ≠ 0) (u v t w : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (hw : 0 < w)
    (hz : B a b c z d = 0)
    (hr : B a b c ((-u) • d - (((1-t)*v) • d + t • z)) (z - v • d) = 0)
    (hs : B a b c (v • d - ((-(1-w)*u) • d + w • z)) (z + u • d) = 0) :
    dot (D.g (((1-t)*v) • d + t • z)) d + dot (D.g ((-(1-w)*u) • d + w • z)) d = 0 := by
  have dd : 0 < B a b c d d := by
    rw [D.polar H,D.self]; exact mul_pos (D.pos d hd) (D.pos d hd)
  have h1 : v*(u+(1-t)*v)*B a b c d d = t*B a b c z z := by
    unfold B at hr hz ⊢
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hr
    linear_combination hr + (u+(1-t)*v-t*v)*hz
  have h2 : u*(v+(1-w)*u)*B a b c d d = w*B a b c z z := by
    unfold B at hs hz ⊢
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hs
    linear_combination hs - (v+(1-w)*u-w*u)*hz
  let k := (1-t)*v/t
  have he : (1-t)*v*w = (1-w)*u*t := by
    apply mul_right_cancel₀ (ne_of_gt (mul_pos (add_pos hu hv) dd))
    linear_combination w*h1 - t*h2
  have er : ((1-t)*v) • d + t • z = t • (k • d + z) := by
    rw [smul_add,smul_smul,show t*k=(1-t)*v by unfold k; field_simp]
  have es : (-(1-w)*u) • d + w • z = w • ((-k) • d + z) := by
    rw [smul_add,smul_smul,show w*(-k)= -(1-w)*u by unfold k; field_simp; linarith]
  rw [er,es,D.g_smul ht,D.g_smul hw]
  let x := k • d + z
  let y := (-k) • d + z
  have eq : D.F x = D.F y := by
    have hq : D.F x ^ 2 = D.F y ^ 2 := by
      rw [H,H]
      unfold x y PlanarJohn.quad
      unfold B at hz
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination 4*k*hz
    nlinarith [D.nonneg x,D.nonneg y]
  have hn : 0 < D.F x := by
    apply D.pos
    intro e
    have ey := (D.zero_iff y).mp (eq.symm.trans (by rw [e,D.zero]))
    have hj : z = 0 := by
      have hh : x+y = (2:ℝ) • z := by unfold x y; module
      rw [e,ey,zero_add] at hh
      exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)
    rw [hj,show B a b c 0 0=0 by simp [B],mul_zero] at h1
    have hh : k = 0 := by
      unfold x at e
      rw [hj,add_zero] at e
      exact (smul_eq_zero.mp e).resolve_right hd
    have he0 : (1-t)*v=0 := (div_eq_zero_iff.mp hh).resolve_right ht.ne'
    rw [he0,add_zero] at h1
    exact (mul_pos (mul_pos hv hu) dd).ne' h1
  change dot (D.g x) d + dot (D.g y) d = 0
  apply mul_left_cancel₀ hn.ne'
  rw [mul_add,mul_zero,← D.polar H x d,eq,← D.polar H y d]
  unfold x y
  unfold B at hz ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination 2*hz
end
end Langi.Data
