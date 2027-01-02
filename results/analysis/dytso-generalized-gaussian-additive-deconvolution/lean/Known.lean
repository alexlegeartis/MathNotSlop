import Tail
import Scale
import Product
noncomputable section
open MeasureTheory Set Filter Topology
namespace DG
/-- The nonempty positive real zero assertion of Dytso et al. (2018), Theorem 3,
    in their density proportional to exp(-|x|^p/2) normalization. -/
def FirstZeroInput : Prop := ∀ p : ℝ, 2<p → ∃ t : ℝ, 0<t ∧ charFun (law p (1/2)) t=0

theorem first_zero (A : FirstZeroInput) {p : ℝ} (hp : 2<p) :
    ∃ t : ℝ, 0<t ∧ F p 1 (t:ℂ)=0 := by
  obtain ⟨x,hx,h⟩ := A p hp
  have ha : (0:ℝ)<1/2 := by norm_num
  have hh : CF (law p (1/2)) (x:ℂ)=0 := by rw [CF_real,h]
  rw [CF_scale (by linarith : 0<p) ha,CF_law (by linarith : 0<p) zero_lt_one] at hh
  refine ⟨x/root p (1/2),div_pos hx (root_pos p ha),?_⟩
  rw [Complex.ofReal_div]
  exact (div_eq_zero_iff.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr (mass_pos (by linarith : 0<p) zero_lt_one).ne')

theorem equal_noneven (A : TailInput) (Z : FirstZeroInput) {p b : ℝ}
    (hp : 2<p) (hb : 1<b) (he : ¬ EvenOrder p)
    (hz : ∀ z : ℂ, F p 1 z=0 → F p 1 ((b:ℂ)*z)=0) : False := by
  obtain ⟨t,ht,htz⟩ := first_zero Z hp
  have H (n : ℕ) : F p 1 ((b^n*t:ℝ):ℂ)=0 := by
    induction n with
    | zero => simpa using htz
    | succ n ih =>
      have hh := hz ((b^n*t:ℝ):ℂ) ih
      rw [show b^(n+1)*t = b*(b^n*t) by rw [pow_succ]; ring,Complex.ofReal_mul]
      exact hh
  have hlim : Tendsto (fun n : ℕ => b^n*t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const ht
  obtain ⟨n,hn⟩ := (hlim.eventually (tail_eventually_nonzero A hp he)).exists
  exact hn (H n)

def PolyF (m : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (Real.exp (-(x^(2*m))):ℂ)*Complex.exp (z*Complex.I*(x:ℂ))

theorem even_F (m : ℕ) (z : ℂ) : F (2*(m:ℝ)) 1 z = PolyF m z := by
  unfold F PolyF
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hm : 2*(m:ℝ) = ((2*m:ℕ):ℝ) := by push_cast; ring
    change (Real.exp (-(1 * |x|^(2*(m:ℝ)))):ℂ)*Complex.exp (z*Complex.I*(x:ℂ)) =
      (Real.exp (-(x^(2*m))):ℂ)*Complex.exp (z*Complex.I*(x:ℂ))
    rw [one_mul,hm,Real.rpow_natCast,(show Even (2*m) from even_two_mul m).pow_abs]

/-- Pólya's real-zero theorem, Kamimoto (1999) Theorem 1.3, k=0. -/
def PolyaInput : Prop := ∀ m : ℕ, 1≤m → ∀ z : ℂ, PolyF m z=0 → z.im=0

theorem even_real_zeros (A : PolyaInput) {p : ℝ} (hp : 2<p) (he : EvenOrder p) :
    ∀ z : ℂ, F p 1 z=0 → z.im=0 := by
  obtain ⟨m,e⟩ := he
  have hm : 1≤m := by
    have H : (1:ℝ)<(m:ℝ) := by linarith [hp,e]
    exact_mod_cast H.le
  intro z hz
  rw [e,even_F] at hz
  exact A m hm z hz
end DG
