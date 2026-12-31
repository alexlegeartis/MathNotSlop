import Moments
import Diagonal
import Window
import Mathlib.Analysis.SpecialFunctions.Sqrt
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def UIsq (P : ℕ→DLaw ℕ) : Prop :=
  ∀ ε : ℝ,0<ε → ∃ H : ℕ, ∀ᶠ n in atTop,squareTail (P n) H≤ENNReal.ofReal ε

def Lattice (p : DLaw ℕ) (g : ℕ) : Prop := ∀ k,p k≠0→g∣k
def Span (p : DLaw ℕ) (g : ℕ) : Prop := 0<g ∧ Lattice p g ∧ ∀ d : ℕ,0<d→Lattice p d→d∣g

structure RegularRows (P : ℕ→DLaw ℕ) (p : DLaw ℕ) (g : ℕ) : Prop where
  unbounded : ∀ H : ℕ, ∃ k : ℕ,H≤k∧p k≠0
  zero_pos : p 0≠0
  span : Span p g
  row_lattice : ∀ n,Lattice (P n) g
  point : ∀ k,Tendsto (fun n => (P n k).toReal) atTop (𝓝 (p k).toReal)
  square_finite : ∀ n,squareTail (P n) 0≠⊤
  limit_square_finite : squareTail p 0≠⊤
  ui : UIsq P
  variance_pos : 0<varianceR p

def ar (K : ℝ) (n : ℕ) : ℝ := K/((n:ℝ)+K+1)
def ae (K : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (ar K n)
theorem ar_pos {K : ℝ} (hK : 0<K) (n : ℕ) : 0<ar K n := by unfold ar; positivity
theorem ar_lt_one {K : ℝ} (hK : 0<K) (n : ℕ) : ar K n<1 := by unfold ar; apply (div_lt_iff₀ (by positivity)).mpr; linarith
theorem ae_pos {K : ℝ} (hK : 0<K) (n : ℕ) : 0<ae K n := ENNReal.ofReal_pos.mpr (ar_pos hK n)
theorem ae_lt_one {K : ℝ} (hK : 0<K) (n : ℕ) : ae K n<1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (ar_lt_one hK n)
theorem ae_real {K : ℝ} (hK : 0<K) (n : ℕ) : (ae K n).toReal=ar K n := ENNReal.toReal_ofReal (ar_pos hK n).le

theorem ar_zero {K : ℝ} (hK : 0<K) : Tendsto (ar K) atTop (𝓝 0) := by
  unfold ar
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_right _ K tendsto_natCast_atTop_atTop))

theorem nar_bound {K : ℝ} (hK : 0<K) (n : ℕ) : (n:ℝ)*ar K n≤K := by
  unfold ar
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith
theorem nar_lim {K : ℝ} (hK : 0<K) : Tendsto (fun n : ℕ=>(n:ℝ)*ar K n) atTop (𝓝 K) := by
  have H := (ar_zero hK).const_mul (K+1)
  have H' := tendsto_const_nhds.sub H (a:=K)
  have E (n : ℕ) : (n:ℝ)*ar K n=K-(K+1)*ar K n := by unfold ar; field_simp; ring
  simpa [← E] using H'

def splitRows (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (n : ℕ) : Revelation (P n) (ae K n) :=
  Classical.choice (reveal_exists (P n) (ae K n) (ae_pos hK n) (ae_lt_one hK n))
def lowRows (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (n : ℕ) : DLaw ℕ := (splitRows P K hK n).low
def highRows (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (n : ℕ) : DLaw ℕ := (splitRows P K hK n).high

theorem sq_bound_of_ui (P : ℕ→DLaw ℕ) (h : UIsq P) :
    ∃ B : ℝ,0<B∧∀ᶠ n in atTop,squareTail (P n) 0≤ENNReal.ofReal B := by
  obtain ⟨H,hH⟩ := h 1 zero_lt_one
  refine ⟨(H:ℝ)^2+1,by positivity,?_⟩
  filter_upwards [hH] with n hn
  have E : squareTail (P n) 0≤(H:ℝ≥0∞)^2+squareTail (P n) H := by
    unfold squareTail
    have H' : (H:ℝ≥0∞)^2=∑' k : ℕ,(H:ℝ≥0∞)^2*(P n) k := by rw [ENNReal.tsum_mul_left,(P n).total,mul_one]
    rw [H',← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk:H≤k
    · simp [hk]
    · simp only [hk,if_false,add_zero,Nat.zero_le,if_true]
      exact mul_le_mul_left (pow_le_pow_left' (show (k:ℝ≥0∞)≤H by exact_mod_cast (le_of_not_ge hk)) 2) ((P n) k)
  apply E.trans
  rw [ENNReal.ofReal_add (by positivity) (by norm_num : (0:ℝ)≤1),ENNReal.ofReal_pow (by positivity)]
  simpa using hn

theorem split_cutoff_grows {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (H : ℕ) : ∀ᶠ n in atTop,H≤(splitRows P K hK n).cutoff := by
  obtain ⟨k,hk,hpk⟩ := R.unbounded H
  have hp0 : 0<(p k).toReal := ENNReal.toReal_pos hpk (p.ne_top k)
  filter_upwards [(R.point k).eventually (lt_mem_nhds (half_lt_self hp0)),(ar_zero hK).eventually (gt_mem_nhds (half_pos hp0))] with n hn ha
  have E : ae K n<P n k := by
    apply (ENNReal.toReal_lt_toReal (ne_top_of_lt (ae_lt_one hK n)) ((P n).ne_top k)).mp
    rw [ae_real hK]
    exact ha.trans hn
  exact hk.trans (high_cutoff (splitRows P K hK n) k E)

theorem high_scaled_sq {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) :
    Tendsto (fun n => ar K n*(squareTail (highRows P K hK n) 0).toReal) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl; exact Eventually.of_forall (fun n=>hl.trans_le (mul_nonneg (ar_pos hK n).le ENNReal.toReal_nonneg))
  · intro ε he
    obtain ⟨H,hH⟩ := R.ui (ε/2) (half_pos he)
    filter_upwards [hH,split_cutoff_grows R hK H] with n hn hh
    have H' := (high_square_bound (splitRows P K hK n) H hh).trans hn
    have E := ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
    rw [ENNReal.toReal_mul,ae_real hK,ENNReal.toReal_ofReal (half_pos he).le] at E
    exact E.trans_lt (half_lt_self he)

theorem low_regular {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) : RegularRows (lowRows P K hK) p g := by
  refine ⟨R.unbounded,R.zero_pos,R.span,?_,?_,?_,R.limit_square_finite,?_,R.variance_pos⟩
  · intro n k hk
    have E := revelation_low_le (splitRows P K hK n) k
    apply R.row_lattice n k
    intro h0
    rw [h0] at E
    have E' := mul_eq_zero.mp (le_zero_iff.mp E)
    exact hk (E'.resolve_left (tsub_pos_of_lt (ae_lt_one hK n)).ne')
  · intro k
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (R.point k) _ (half_pos he),(ar_zero hK).eventually (gt_mem_nhds (half_pos he))] with n hn ha
    have H := low_point_close (splitRows P K hK n) k
    rw [ae_real hK] at H
    change |(lowRows P K hK n k).toReal-(P n k).toReal|≤ar K n at H
    exact (dist_triangle _ ((P n k).toReal) _).trans_lt (by simp only [Real.dist_eq] at hn ⊢; linarith)
  · intro n
    exact low_square_ne_top (splitRows P K hK n) (R.square_finite n)
  · intro ε he
    obtain ⟨H,hH⟩ := R.ui (ε/2) (half_pos he)
    refine ⟨H,?_⟩
    filter_upwards [hH,(ar_zero hK).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn ha
    have H' := (low_square_bound (splitRows P K hK n) H).trans hn
    have aeHalf : ae K n≤(1/2:ℝ≥0∞) := by
      exact (ENNReal.toReal_le_toReal (ne_top_of_lt (ae_lt_one hK n)) (by simp)).mp (by rw [ae_real hK]; norm_num; linarith)
    have C : (1/2:ℝ≥0∞)≤1-ae K n := by
      apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.sub_ne_top ENNReal.one_ne_top)).mp
      rw [ENNReal.toReal_sub_of_le (ae_lt_one hK n).le ENNReal.one_ne_top,ENNReal.toReal_one,ae_real hK]
      norm_num
      linarith
    have Z := (mul_le_mul_left C _).trans H'
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (1/2:ℝ≥0∞)≠0) (by simp)).mp
    have Eq : (1/2:ℝ≥0∞)*ENNReal.ofReal ε=ENNReal.ofReal (ε/2) := by
      rw [← show ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
      congr 1; ring
    rw [Eq]; exact Z

end
end Janson

