import Sharp
import LogRatio
import WitnessBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open Real Set Filter Topology
open scoped BigOperators Classical
namespace DS
universe u

theorem upper_threshold_eventual {q : ℝ} (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, 2≤n ∧ (n:ℝ)^(1/((n:ℝ)-1))≤q := by
  have ht : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.log_pos hq
  have hh := (isLittleO_log_rpow_atTop (show 0<(1:ℝ) by norm_num)).bound (show 0<Real.log q/2 by positivity)
  filter_upwards [ht.eventually hh,eventually_ge_atTop (2:ℕ)] with n H hn
  refine ⟨hn,?_⟩
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hl0 := Real.log_pos (by linarith : 1<(n:ℝ))
  change ‖Real.log (n:ℝ)‖≤Real.log q/2*‖(n:ℝ)^(1:ℝ)‖ at H
  rw [Real.norm_eq_abs,abs_of_pos hl0,Real.rpow_one,Real.norm_eq_abs,abs_of_pos hn0] at H
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 _) (by linarith : 0<q)).mp
  rw [Real.log_rpow hn0]
  have hD : 0<(n:ℝ)-1 := by linarith
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hD]
  nlinarith [mul_nonneg (by linarith : 0≤(n:ℝ)-2) hl.le]

theorem eventual_poset (q : ℝ) (hq : 1<q) :
    ∃ C : ℕ,∀ (α : Type u) [Fintype α] [PartialOrder α], C≤countI α →
      (Fintype.card α:ℝ)≤score q α := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (upper_threshold_eventual hq)
  refine ⟨2^K+1,?_⟩
  intro α _ _ h
  have hN := count_le (α:=α)
  have hn : K≤Fintype.card α := by
    by_contra! h'
    have hh := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) h'.le
    omega
  exact size_conditional α (hK _ hn).1 (hK _ hn).2

def bases (n : ℕ) : Set ℝ :=
  {c | 1<c ∧ ∀ (α : Type) [Fintype α] [PartialOrder α], Fintype.card α=n →
    (n:ℝ)≤score (Real.sqrt c) α}
def cBest (n : ℕ) : ℝ := sInf (bases n)

theorem bases_nonempty (n : ℕ) : (bases n).Nonempty := by
  obtain ⟨q,hq,hroot⟩ := root_exists
  have hq1 : 1<q := by unfold p1 at hq; linarith
  refine ⟨q^2,by nlinarith,?_⟩
  intro α _ _ hn
  rw [Real.sqrt_sq (by linarith : 0≤q),←hn]
  exact (sharp_at_root q hq hroot α).1
theorem bases_bddBelow (n : ℕ) : BddBelow (bases n) :=
  ⟨1,fun c hc=>hc.1.le⟩
theorem best_ge_one (n : ℕ) : 1≤cBest n :=
  le_csInf (bases_nonempty n) (fun c hc=>hc.1.le)
theorem best_upper {n : ℕ} (hn : 2≤n) :
    cBest n≤(n:ℝ)^(2/((n:ℝ)-1)) := by
  apply csInf_le (bases_bddBelow n)
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 : (0:ℝ)≤n := by positivity
  refine ⟨Real.one_lt_rpow hn' (div_pos (by norm_num) (sub_pos.mpr hn')),?_⟩
  intro α _ _ ha
  have he : Real.sqrt ((n:ℝ)^(2/((n:ℝ)-1)))=(n:ℝ)^(1/((n:ℝ)-1)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0]
    congr 1; ring
  rw [he,←ha]
  exact size_conditional α (ha.symm ▸ hn) (by rw [ha])
theorem best_lower_eventual {ε : ℝ} (hε : 0<ε) (hε' : ε<1) :
    ∀ᶠ n : ℕ in atTop, Real.exp (2*(1-ε)*Real.log n/n)≤cBest n := by
  filter_upwards [witness_eventual hε hε',eventually_ge_atTop (2:ℕ)] with n H hn
  let t0 := ⌈2*Real.log n/Real.log 2⌉₊
  let r0 := n-t0
  let q := Real.exp ((1-ε)*Real.log n/n)
  change 1≤t0 ∧ 1≤r0 ∧ (t0:ℝ)*q^r0+(n:ℝ)*q^((r0:ℤ)-(2^t0:ℕ))<n at H
  obtain ⟨ht,hr,hineq⟩ := H
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hq : 1<q := Real.one_lt_exp_iff.mpr (div_pos (mul_pos (sub_pos.mpr hε') (Real.log_pos hn')) (by positivity))
  let A := Fan t0 r0
  have hcard : Fintype.card A=n := by rw [Fan.count]; dsimp [r0] at hr ⊢; omega
  have hS := full_score_upper (Fan.chain t0 r0) (Fan.full (m:=t0) (by omega) r0) hq.le
  rw [Fan.count_min (m:=t0) (by omega),Fan.count_rest (m:=t0) (by omega)] at hS
  have hlt : score q A<n := by
    have hrn : (r0:ℝ)≤n := by exact_mod_cast Nat.sub_le n t0
    exact hS.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right hrn (zpow_pos (show 0<q by linarith) ((r0:ℤ)-(2^t0:ℕ))).le) _).trans_lt hineq)
  apply le_csInf (bases_nonempty n)
  intro c hc
  change 1<c ∧ _ at hc
  have hs : 1<Real.sqrt c := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hc.1
  have hgood := hc.2 A hcard
  have hcq : q≤Real.sqrt c := by
    by_contra! ht
    have hh := score_transfer (α:=A) (p:=Real.sqrt c) (q:=q) hs ht.le (by rw [hcard]; exact hgood)
    rw [hcard] at hh
    linarith
  have he : Real.exp (2*(1-ε)*Real.log n/n)=q^2 := by
    unfold q
    rw [←Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [he,←Real.sq_sqrt (by linarith : 0≤c)]
  exact pow_le_pow_left₀ (by linarith) hcq 2

theorem best_log_asymptotic :
    Tendsto (fun n : ℕ=>Real.log (cBest n)/(2*Real.log n/n)) atTop (𝓝 1) := by
  exact log_ratio (Filter.Eventually.of_forall (fun n=>zero_lt_one.trans_le (best_ge_one n)))
    ((eventually_ge_atTop (2:ℕ)).mono (fun n hn=>best_upper hn)) (fun _ hε hε'=>best_lower_eventual hε hε')

end DS
