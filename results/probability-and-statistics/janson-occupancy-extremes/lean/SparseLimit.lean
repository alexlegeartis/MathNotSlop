import SparseFinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.Finite
open scoped BigOperators Topology
open Filter Finset
namespace Janson
noncomputable section

def PositiveRadius (w : ℕ→ℝ) : Prop := ∃ u : ℝ, 0<u ∧ Summable (fun k : ℕ => w k*u^k)

theorem weight_growth (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (hρ : PositiveRadius w) :
    ∃ G C : ℝ, 1≤G ∧ 0≤C ∧ ∀ k : ℕ,w k≤C*G^k*w 0 := by
  obtain ⟨u,hu,hs⟩ := hρ
  let G := max 1 u⁻¹
  let S := ∑' k : ℕ,w k*u^k
  let C := S/w 0
  have H (k : ℕ) : w k*u^k≤S := hs.le_tsum k (fun j _ => mul_nonneg (hw j) (pow_nonneg hu.le _))
  have hS : 0≤S := (mul_nonneg (hw 0) (pow_nonneg hu.le 0)).trans (H 0)
  have hc : 0≤C := div_nonneg hS h0.le
  refine ⟨G,C,le_max_left _ _,hc,?_⟩
  intro k
  calc
    w k = (w k*u^k)*(u⁻¹)^k := by rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hu.ne',one_pow,mul_one]
    _ ≤ S*(u⁻¹)^k := mul_le_mul_of_nonneg_right (H k) (pow_nonneg (inv_nonneg.mpr hu.le) _)
    _ ≤ S*G^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hu.le) (le_max_right _ _) _) hS
    _ = _ := by dsimp [C]; field_simp

theorem sparse_small (m : ℕ→ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 0)) {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    ∀ᶠ n in atTop, (m n:ℝ)*a≤((n:ℝ)-(m n:ℝ))*c := by
  have hA : 0<a+c := add_pos ha hc
  have hδ : 0<c/(a+c) := div_pos hc hA
  filter_upwards [hm.eventually (gt_mem_nhds hδ),eventually_gt_atTop (0:ℕ)] with n h hn
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  -- Work directly from the ratio bound.
  have Hd := (lt_div_iff₀ hA).mp (show (m n:ℝ)/(n:ℝ)<c/(a+c) from h)
  have E : (m n:ℝ)*(a+c) < c*(n:ℝ) := by
    apply (div_lt_iff₀ hnr).mp
    convert Hd using 1 <;> ring
  nlinarith

theorem sparse_n_gt (m : ℕ→ℕ) (hm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, m n<n := by
  filter_upwards [hm.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_gt_atTop (0:ℕ)] with n h hn
  have H := (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp h
  exact_mod_cast (show (m n:ℝ)<(n:ℝ) by simpa using H)

theorem exp_threshold {ε : ℝ} (he : 0<ε) (n : ℕ) (hn : 0<n) :
    (n:ℝ)^4≤(Real.exp (4/ε))^⌈ε*Real.log n⌉₊ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have H := Nat.le_ceil (ε*Real.log n)
  have h4 : 0≤(4:ℝ)/ε := div_nonneg (by norm_num) he.le
  have E := mul_le_mul_of_nonneg_left H h4
  have E' : (4:ℝ)*Real.log n≤(4/ε:ℝ)*(⌈ε*Real.log n⌉₊:ℝ) := by
    have Eq : (4/ε:ℝ)*(ε*Real.log n)=4*Real.log n := by field_simp
    rw [Eq] at E
    exact E
  calc
    (n:ℝ)^4 = Real.exp ((4:ℝ)*Real.log n) := by
      change (n:ℝ)^4 = Real.exp ((↑(4:ℕ):ℝ)*Real.log n)
      rw [Real.exp_nat_mul,Real.exp_log hnR]
    _ ≤ Real.exp ((4/ε:ℝ)*(⌈ε*Real.log n⌉₊:ℝ)) := Real.exp_le_exp.mpr E'
    _ = _ := by rw [mul_comm,Real.exp_nat_mul]

/-- Whole zero-density conjecture. Actual finite weighted law, all weight
    sequences with positive radius. No conditioning-probability lower bound. -/
theorem pinned_sparse_maximum (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0)
    (hpos : ∃ d : ℕ,0<d∧0<w d) (hρ : PositiveRadius w) (m : ℕ→ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hZ : ∀ᶠ n in atTop, 0<Z w n (m n) (m n)) (ε : ℝ) (he : 0<ε) :
    Tendsto (fun n : ℕ => maxProb w n (m n) ⌈ε*Real.log n⌉₊) atTop (𝓝 0) := by
  obtain ⟨d,hd,hpd⟩ := hpos
  obtain ⟨G,C,hG,hC,hgrowth⟩ := weight_growth w hw h0 hρ
  let R := Real.exp (4/ε)
  have hR : 1≤R := Real.one_le_exp (div_nonneg (by norm_num) he.le)
  have Bpos : 0<G*R := mul_pos (by linarith) (Real.exp_pos _)
  have hrep : ∀ᶠ n in atTop, ∀ r : Fin d, (m n:ℝ)*w 0≤((n:ℝ)-(m n:ℝ))*w (representative w d r) :=
    eventually_all.mpr (fun r => sparse_small m hm h0 (rep_pos w d r h0))
  have hstep0 := sparse_small m hm h0 (mul_pos (inv_pos.mpr (pow_pos Bpos d)) hpd)
  have hstep : ∀ᶠ n in atTop, (m n:ℝ)*w 0≤((G*R)^d)⁻¹*((n:ℝ)-(m n:ℝ))*w d :=
    hstep0.mono (fun n h => by convert h using 1 <;> ring)
  let A := C*(G*R)^(repBound w d)
  have A0 : 0≤A := mul_nonneg hC (pow_nonneg Bpos.le _)
  have H : ∀ᶠ n in atTop, maxProb w n (m n) ⌈ε*Real.log n⌉₊ ≤ A*(1/(n:ℝ))^2 := by
    filter_upwards [sparse_n_gt m hm,hZ,hrep,hstep,eventually_gt_atTop (0:ℕ)] with n hn hz hr hs hn0
    have H := finite_max_bound (K:=⌈ε*Real.log n⌉₊) w hw h0 hd hpd hn hG hR hC hgrowth hr hs hz
    have Hpow := exp_threshold he n hn0
    have nr : (0:ℝ)<n := by exact_mod_cast hn0
    have hmN : ((m n:ℕ):ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m n+1≤n by omega)
    apply le_trans H
    change (n:ℝ)*(m n+1)*(A/R^⌈ε*Real.log n⌉₊)≤A*(1/(n:ℝ))^2
    have H1 : A/R^⌈ε*Real.log n⌉₊≤A/(n:ℝ)^4 := div_le_div_of_nonneg_left A0 (pow_pos nr _) Hpow
    calc
      _ ≤ (n:ℝ)*(n:ℝ)*(A/R^⌈ε*Real.log n⌉₊) := by gcongr
      _ ≤ (n:ℝ)*(n:ℝ)*(A/(n:ℝ)^4) := mul_le_mul_of_nonneg_left H1 (mul_nonneg nr.le nr.le)
      _ = _ := by field_simp
  have Hlim : Tendsto (fun n : ℕ => A*(1/(n:ℝ))^2) atTop (𝓝 0) := by
    have Hn : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (Hn.pow 2).const_mul A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hlim
    (Eventually.of_forall (fun n => div_nonneg (maxW_nonneg w hw _ _ _) (Z_nonneg w hw _ _ _))) H
end
end Janson

