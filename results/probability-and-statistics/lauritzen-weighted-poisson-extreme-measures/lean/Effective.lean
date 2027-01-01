import Geo
import Block
import Mathlib.Data.Nat.Find

noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Lauritzen

lemma moment0_geom {q:ℝ} (hq:0≤q) (hq1:q≤1) (n:ℕ) : (1-q)*moment 0 q 0 n ≤ 1 := by
  have he : (1-q)*moment 0 q 0 n = q-q^(n+1) := by
    induction n with
    | zero => simp [moment]
    | succ n ih =>
      have H : moment 0 q 0 (n+1)=moment 0 q 0 n+q^(n+1) := by simp [moment,Nat.Ico_zero_eq_range,sum_range_succ]
      rw [H,mul_add,ih,show n+1+1=n+(1+1) by omega,pow_succ q (n+1)]
      ring
  rw [he]; nlinarith [pow_nonneg hq (n+1)]
lemma geom1 {q:ℝ} (hq:0≤q) (hq1:q<1) (n:ℕ) : moment 1 q 0 n ≤ (1-q)⁻¹^2 := by
  have hstep := moment_step 0 n hq (by intro x hx; norm_num)
  norm_num at hstep
  have h0 := moment0_geom hq hq1.le n
  have H := mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr hq1.le)
  have hpos : 0<1-q := by linarith
  have hb : (1-q)^2*moment 1 q 0 n≤1 := by nlinarith
  rw [inv_pow,←one_div]
  exact (le_div_iff₀ (pow_pos hpos 2)).mpr (by nlinarith)
lemma geom2 {q:ℝ} (hq:0≤q) (hq1:q<1) (n:ℕ) : moment 2 q 0 n ≤ 2*((1-q)⁻¹)^3 := by
  have hstep := moment_step 1 n hq (by intro x hx; norm_num; nlinarith)
  norm_num at hstep
  have h1 := geom1 hq hq1 n
  have hpos : 0<1-q := by linarith
  have H : moment 2 q 0 n≤2*moment 1 q 0 n/(1-q) := (le_div_iff₀ hpos).mpr (by nlinarith)
  calc
    _≤_ := H
    _≤2*((1-q)⁻¹)^2/(1-q) := div_le_div_of_nonneg_right (by gcongr) hpos.le
    _=_ := by rw [div_eq_mul_inv,pow_succ]; ring
lemma geom3 {q:ℝ} (hq:0≤q) (hq1:q<1) (n:ℕ) : moment 3 q 0 n ≤ 6*((1-q)⁻¹)^4 := by
  have hstep:=step3 n hq
  have h2:=geom2 hq hq1 n
  have hpos:0<1-q:=by linarith
  have H : moment 3 q 0 n≤3*moment 2 q 0 n/(1-q):=(le_div_iff₀ hpos).mpr (by nlinarith)
  calc
    _≤_ := H
    _≤3*(2*((1-q)⁻¹)^3)/(1-q) := div_le_div_of_nonneg_right (by gcongr) hpos.le
    _=_ := by rw [div_eq_mul_inv,pow_succ]; ring

lemma moment_interval_le_full (p:ℕ) {q:ℝ} (hq:0≤q) (h n:ℕ) : moment p q h n≤moment p q 0 n := by
  unfold moment
  exact sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_Ico.mpr ⟨Nat.zero_le _,(mem_Ico.mp hi).2⟩) (by intros; positivity)
lemma moment_le_power {q:ℝ} (hq:0≤q) (hq1:q≤1) (p h n:ℕ) : moment p q h n≤(n:ℝ)^(p+1) := by
  unfold moment
  calc
    _ ≤ ∑ _i∈Ico h n,(n:ℝ)^p := by
      apply sum_le_sum; intro i hi
      have H : ((i+1:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast (show i+1≤n from (mem_Ico.mp hi).2)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) H _) (pow_nonneg hq _)).trans
        (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1 : q^(i+1)≤1) (show 0≤(n:ℝ)^p by positivity))
    _ ≤ (n:ℝ)*(n:ℝ)^p := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n h) (by positivity)
    _ = _ := by ring

-- Pick the longest initial block with all weights still at least 1/2.
def effective (q:ℝ) (n:ℕ) : ℕ := Nat.findGreatest (fun j=> (1:ℝ)/2≤q^j) n
lemma effective_le (q:ℝ) (n:ℕ) : effective q n≤n := Nat.findGreatest_le _
lemma effective_spec (q:ℝ) (n:ℕ) : (1:ℝ)/2≤q^(effective q n) := by
  unfold effective; exact Nat.findGreatest_spec (P:=fun j=>(1:ℝ)/2≤q^j) (m:=0) (Nat.zero_le _) (by norm_num)
lemma effective_eq {q:ℝ} (hq:1≤q) (n:ℕ) : effective q n=n := by
  unfold effective; apply Nat.findGreatest_eq; exact (by norm_num : (1:ℝ)/2≤1).trans (one_le_pow₀ hq)
lemma effective_weight {q:ℝ} (hq:0≤q) {n j:ℕ} (hj:j≤effective q n) : (1:ℝ)/2≤q^j := by
  by_cases H:q≤1
  · exact (effective_spec q n).trans (pow_le_pow_of_le_one hq H hj)
  · exact (by norm_num : (1:ℝ)/2≤1).trans (one_le_pow₀ (by linarith))
lemma effective_fail {q:ℝ} {n k:ℕ} (hk:effective q n<k) (hkn:k≤n) : q^k<(1:ℝ)/2 :=
  lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun j=>(1:ℝ)/2≤q^j) hk hkn)
lemma bernoulli_gap {q:ℝ} (hq:0≤q) {k:ℕ} (hk:q^k<(1:ℝ)/2) :
    q<1 ∧ (1-q)⁻¹<2*(k:ℝ) := by
  have hq1 : q<1 := by by_contra! h; have H:=one_le_pow₀ h (n:=k); linarith
  have H:=(one_add_mul_sub_le_pow (show (-1:ℝ)≤q by linarith) k)
  have H' : (1:ℝ)<2*(k:ℝ)*(1-q) := by nlinarith
  refine ⟨hq1,?_⟩
  rw [←one_div]
  exact (div_lt_iff₀ (show 0<1-q by linarith)).mpr (by nlinarith)

lemma effective_tendsto {q:ℕ→ℝ} {n:ℕ→ℕ} (hq:∀ᶠ i in atTop,0≤q i)
    (hn:Tendsto n atTop atTop) (hm:Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop) :
    Tendsto (fun i=>effective (q i) (n i)) atTop atTop := by
  apply tendsto_atTop.2; intro k
  filter_upwards [hq,(tendsto_atTop.1 hn) k,(tendsto_atTop.1 hm) ((2*(k:ℝ))^2+1)] with i hi hni hmi
  by_contra! hb
  obtain ⟨hql,hgap⟩:=bernoulli_gap hi (effective_fail hb hni)
  have H:=geom1 hi hql (n i)
  have HH := pow_le_pow_left₀ (show 0≤(1-q i)⁻¹ by positivity) hgap.le 2
  nlinarith

lemma effective_lower {q:ℝ} (hq:0≤q) {h n:ℕ} (hh:h≤effective q n / 2) :
    ((effective q n:ℕ):ℝ)^3/16≤moment 2 q h n := by
  have H:=EffectiveBlock.lower h (effective q n) n hh (effective_le q n) q (1/2) hq (by norm_num)
    (fun j hj=>effective_weight hq hj)
  unfold moment; nlinarith
lemma smallq_upper {q:ℝ} (hq:0≤q) (hq1:q≤1) {h n:ℕ} (hm:0<effective q n) :
    moment 2 q h n≤128*((effective q n:ℕ):ℝ)^3 ∧
    moment 3 q h n≤1536*((effective q n:ℕ):ℝ)^4 := by
  let m:=effective q n
  have hm' : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  by_cases he:m=n
  · rw [show effective q n=n from he]
    exact ⟨(moment_le_power hq hq1 2 h n).trans (by norm_num; nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3]),
      (moment_le_power hq hq1 3 h n).trans (by norm_num; nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4])⟩
  have he' : m<n:=lt_of_le_of_ne (effective_le q n) he
  obtain ⟨hql,hgap⟩:=bernoulli_gap hq (effective_fail (show effective q n<m+1 by omega) (by omega : m+1≤n))
  have H : (1-q)⁻¹≤4*(m:ℝ) := by push_cast at hgap; linarith
  have Hu2 := (moment_interval_le_full 2 hq h n).trans (geom2 hq hql n)
  have Hu3 := (moment_interval_le_full 3 hq h n).trans (geom3 hq hql n)
  have Hpos : 0≤(1-q)⁻¹ := by positivity
  have H2:=pow_le_pow_left₀ Hpos H 3
  have H3:=pow_le_pow_left₀ Hpos H 4
  change moment 2 q h n≤128*(m:ℝ)^3 ∧ moment 3 q h n≤1536*(m:ℝ)^4
  constructor <;> nlinarith

end Lauritzen
