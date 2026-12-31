import Periodic
import Lift
import Bounded
import Suff
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

def ConvolutionOrder (p q : Law ℤ) : Prop := ∃ r : Law ℤ, ∀ k, p k=conv q r k

/-- All positive bounded periodic environments of a specified period. -/
def PeriodicComparison (n N : ℕ) [NeZero N] (p q : Law ℤ) : Prop :=
  ∀ (f : ZMod N→ℝ), (∀ j,0<f j) → ∀ B,
    (∫⁻ W,loss p B W ∂periodicMeasure n f) ≤ ∫⁻ W,loss q B W ∂periodicMeasure n f

theorem periodic_implies_fintest {N : ℕ} [NeZero N] (n : ℕ) (p q : Law ℤ)
    (h : PeriodicComparison n N p q) : FinTest (residue N p) (residue N q) := by
  intro f hf B
  have H := h f hf B
  rw [periodic_loss_integral n p f hf B,periodic_loss_integral n q f hf B] at H
  have hn : (N:ℝ≥0∞)≠0 := by simp [NeZero.ne N]
  have ht : (N:ℝ≥0∞)≠⊤ := by simp
  have H' := mul_le_mul_of_nonneg_left H (show 0≤(N:ℝ≥0∞) from bot_le)
  simp only [← mul_assoc,ENNReal.mul_inv_cancel hn ht,one_mul] at H'
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg (fun _ _ => le_max_right _ _))).mp H'

theorem universal_to_periodic (n : ℕ) {N : ℕ} [NeZero N] (p q : Law ℤ)
    (h : Universal (n+1) p q) : PeriodicComparison n N p q :=
  fun f _ B => h _ (periodic_probability n f) (periodic_admissible n f) B

theorem universal_necessity (n : ℕ) (p q : Law ℤ) (h : Universal (n+1) p q) :
    ConvolutionOrder p q :=
  all_periods_criterion p q (fun k => universal_implies_periodic (N:=k+1) n p q h)

theorem pinned_criterion (n : ℕ) (p q : Law ℤ) :
    (Universal (n+1) p q ↔ ConvolutionOrder p q) ∧
    ((∀ k : ℕ, PeriodicComparison n (k+1) p q) ↔ ConvolutionOrder p q) := by
  constructor
  · exact ⟨universal_necessity n p q,fun ⟨r,h⟩ => conv_sufficient _ p q r h⟩
  · constructor
    · intro h
      exact all_periods_criterion p q (fun k => periodic_implies_fintest n p q (h k))
    · rintro ⟨r,h⟩ k
      exact universal_to_periodic n p q (conv_sufficient _ p q r h)

theorem pinned_single_period (n : ℕ) {N : ℕ} [NeZero N] {K : ℤ} (hK : 1≤K)
    (hN : 6*K<(N:ℤ)) (p q : Law ℤ) (hp : Supported K p) (hq : Supported K q) :
    PeriodicComparison n N p q ↔ ConvolutionOrder p q := by
  exact ⟨fun h => single_period_criterion hK hN p q hp hq (periodic_implies_fintest n p q h),
    fun ⟨r,h⟩ => universal_to_periodic n p q (conv_sufficient _ p q r h)⟩

/-- Endpoints of the actual support of a finite probability on Z. -/
def Endpoints (p : Law ℤ) (l u : ℤ) : Prop :=
  0<p l ∧ 0<p u ∧ ∀ x, 0<p x → l≤x ∧ x≤u

theorem conv_pos (p q r : Law ℤ) (h : ∀ k,p k=conv q r k) {a b : ℤ}
    (ha : 0<q a) (hb : 0<r b) : 0<p (a+b) := by
  rw [h,conv]
  have hs : Summable (fun i : ℤ => q i*r (a+b-i)) :=
    q.summable.of_nonneg_of_le (fun i => mul_nonneg (q.nonneg i) (r.nonneg _))
      (fun i => mul_le_of_le_one_right (q.nonneg i) (r.le_one _))
  have H := hs.le_tsum a (fun i _ => mul_nonneg (q.nonneg i) (r.nonneg _))
  exact (mul_pos ha hb).trans_le (by simpa using H)

theorem equal_diameter_point_mass (p q r : Law ℤ) (h : ∀ k,p k=conv q r k)
    {lP uP lQ uQ : ℤ} (hp : Endpoints p lP uP) (hq : Endpoints q lQ uQ)
    (he : uP-lP=uQ-lQ) :
    ∀ x, r x=if x=lP-lQ then 1 else 0 := by
  have H (x : ℤ) (hx : 0<r x) : x=lP-lQ := by
    have H1 := (hp.2.2 (lQ+x) (conv_pos p q r h hq.1 hx)).1
    have H2 := (hp.2.2 (uQ+x) (conv_pos p q r h hq.2.1 hx)).2
    omega
  have hz (x : ℤ) (hx : x≠lP-lQ) : r x=0 :=
    le_antisymm (le_of_not_gt (fun e => hx (H x e))) (r.nonneg x)
  have ht := r.total
  rw [tsum_eq_single (lP-lQ) (fun x hx => hz x hx)] at ht
  intro x
  by_cases hx : x=lP-lQ
  · rw [hx,if_pos rfl,ht]
  · simp [hx,hz x hx]

theorem symmetric_endpoints (p : Law ℤ) {l u : ℤ} (h : Endpoints p l u)
    (hs : ∀ x,p (-x)=p x) : l+u=0 := by
  have h1 := (h.2.2 (-l) (by rw [hs]; exact h.1)).2
  have h2 := (h.2.2 (-u) (by rw [hs]; exact h.2.1)).1
  omega

theorem symmetric_equal_diameter (p q : Law ℤ) (h : ConvolutionOrder p q)
    {lP uP lQ uQ : ℤ} (hp : Endpoints p lP uP) (hq : Endpoints q lQ uQ)
    (he : uP-lP=uQ-lQ) (hsp : ∀ x,p (-x)=p x) (hsq : ∀ x,q (-x)=q x) :
    ∀ k,p k=q k := by
  obtain ⟨r,hr⟩ := h
  have hP := symmetric_endpoints p hp hsp
  have hQ := symmetric_endpoints q hq hsq
  have heq : lP-lQ=0 := by omega
  have hR := equal_diameter_point_mass p q r hr hp hq he
  rw [heq] at hR
  intro k
  rw [hr,conv,tsum_eq_single k]
  · simp [hR]
  · intro j hj
    have H : k-j≠0 := by omega
    simp [hR,H]

end
end Junk

