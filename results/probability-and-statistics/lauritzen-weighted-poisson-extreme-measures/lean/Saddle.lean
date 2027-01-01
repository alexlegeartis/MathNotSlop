import Scale
import Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace Lauritzen

lemma mean_zero (n:ℕ) : moment 1 0 0 n=0 := by
  unfold moment; apply sum_eq_zero; intro i hi; rw [zero_pow (by omega : i+1≠0),mul_zero]
lemma mean_ge_q {q:ℝ} (hq:0≤q) {n:ℕ} (hn:0<n) : q≤moment 1 q 0 n := by
  have H:=single_le_sum (f:=fun i:ℕ=>((i+1:ℕ):ℝ)^1*q^(i+1)) (fun i _=>by positivity) (Finset.mem_Ico.mpr ⟨le_rfl,hn⟩)
  simpa [moment] using H
lemma mean_continuous (n:ℕ) : Continuous (fun q=>moment 1 q 0 n) := by unfold moment; fun_prop
lemma mean_strict {n:ℕ} (hn:0<n) : StrictMonoOn (fun q=>moment 1 q 0 n) (Ici (0:ℝ)) := by
  intro a ha b hb hab
  unfold moment
  apply sum_lt_sum
  · intro i hi; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (by positivity)
  · refine ⟨0,Finset.mem_Ico.mpr ⟨le_rfl,hn⟩,?_⟩
    simpa using hab
lemma mean_exists {n:ℕ} (hn:0<n) {t:ℝ} (ht:0<t) : ∃ q:ℝ,0<q ∧ moment 1 q 0 n=t := by
  have H:=intermediate_value_Icc ht.le (mean_continuous n).continuousOn
  have he : t∈Icc (moment 1 0 0 n) (moment 1 t 0 n) := ⟨by rw [mean_zero]; exact ht.le,mean_ge_q ht.le hn⟩
  obtain ⟨q,hq,hval⟩ := H he
  change moment 1 q 0 n=t at hval
  have hq0:0<q := lt_of_le_of_ne hq.1 (fun h=>by rw [←h,mean_zero] at hval; linarith)
  exact ⟨q,hq0,hval⟩

lemma saddle_exists_seq {n:ℕ→ℕ} {t:ℕ→ℕ} (hn:∀ i,0<n i) (ht:Tendsto t atTop atTop) :
    ∃ q:ℕ→ℝ,(∀ i,0<q i) ∧ (∀ᶠ i in atTop,moment 1 (q i) 0 (n i)=t i) := by
  classical
  have H : ∀ i:ℕ,∃ q:ℝ,0<q ∧ (0<t i→moment 1 q 0 (n i)=t i) := by
    intro i; by_cases h:0<t i
    · obtain ⟨q,hq,he⟩:=mean_exists (hn i) (show (0:ℝ)<(t i:ℝ) by exact_mod_cast h)
      exact ⟨q,hq,fun _=>he⟩
    · exact ⟨1,zero_lt_one,fun H=>(h H).elim⟩
  choose q hq hqe using H
  exact ⟨q,hq,((tendsto_atTop.1 ht) 1).mono (fun i H=>hqe _ H)⟩

lemma head_moment_bound (p k:ℕ) {q:ℝ} (hq:0≤q) :
    moment p q 0 k ≤ (k:ℝ)^(p+1)*max 1 (q^k) := by
  unfold moment
  calc
    _≤∑ _i∈Finset.Ico 0 k,(k:ℝ)^p*max 1 (q^k):=by
      apply sum_le_sum; intro i hi
      have H : ((i+1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast (show i+1≤k from (Finset.mem_Ico.mp hi).2)
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) H _)
      · by_cases hq1:q≤1
        · exact (pow_le_one₀ hq hq1).trans (le_max_left _ _)
        · exact (pow_le_pow_right₀ (by linarith) (show i+1≤k from (Finset.mem_Ico.mp hi).2)).trans (le_max_right _ _)
      · positivity
      · positivity
    _=_:=by simp [Nat.card_Ico,pow_succ]; ring
lemma sigma_ge_head {q:ℝ} (hq:1≤q) {k n:ℕ} (hn:2*k≤n) (hn0:0<n) :
    (n:ℝ)*q^k≤sigma q 0 n := by
  have hq0:0≤q:=by linarith
  have H:=last_var_lower hq0 hn0
  have HP : (q^k)^2≤q^n:=by rw [←pow_mul]; exact pow_le_pow_right₀ hq (by omega)
  have H' : ((n:ℝ)*q^k)^2≤sigma q 0 n^2:=by
    rw [sigma_sq hq0,mul_pow]; exact (mul_le_mul_of_nonneg_left HP (by positivity)).trans H
  exact le_of_not_gt (fun hn'=>(not_lt_of_ge H') (pow_lt_pow_left₀ hn' (Real.sqrt_nonneg _) (by decide : 2≠0)))

lemma head_scale_limit (p k:ℕ) {q:ℕ→ℝ} {n:ℕ→ℕ} (hq:∀ᶠ i in atTop,0<q i)
    (hn:Tendsto n atTop atTop) (hs:Tendsto (fun i=>sigma (q i) 0 (n i)) atTop atTop) :
    Tendsto (fun i=>moment p (q i) 0 k/sigma (q i) 0 (n i)) atTop (𝓝 0) := by
  let s:=fun i=>sigma (q i) 0 (n i)
  have Hs := tendsto_inv_atTop_zero.comp hs
  have Hn := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn : Tendsto (fun i=>(n i:ℝ)) atTop atTop)
  have H := (Hs.add Hn).const_mul ((k:ℝ)^(p+1))
  simp only [add_zero,mul_zero] at H
  apply squeeze_zero' ?_ ?_ H
  · filter_upwards [hq] with i hi
    exact div_nonneg (moment_nonneg p hi.le _ _) (Real.sqrt_nonneg _)
  · filter_upwards [hq,(tendsto_atTop.1 hn) (2*k+1)] with i hi hni
    have hs0:=sigma_pos hi (show 0<n i by omega)
    have hb:=head_moment_bound p k hi.le
    change moment p (q i) 0 k/(s i)≤((k:ℝ)^(p+1))*((s i)⁻¹+(n i:ℝ)⁻¹)
    by_cases hq1:q i≤1
    · have hmax : max 1 (q i^k)=1:=max_eq_left (pow_le_one₀ hi.le hq1)
      rw [hmax,mul_one] at hb
      exact (div_le_div_of_nonneg_right hb hs0.le).trans (by rw [div_eq_mul_inv]; gcongr; exact le_add_of_nonneg_right (by positivity))
    · have hmax : max 1 (q i^k)=q i^k:=max_eq_right (one_le_pow₀ (by linarith))
      rw [hmax] at hb
      have hnR : 0<(n i:ℝ):=by exact_mod_cast (show 0<n i by omega)
      have Hge := sigma_ge_head (show 1≤q i by linarith) (show 2*k≤n i by omega) (show 0<n i by omega)
      have Hrat : q i^k/(s i)≤(n i:ℝ)⁻¹:=by
        rw [←one_div]; apply (div_le_div_iff₀ hs0 hnR).mpr; nlinarith
      calc
        _≤((k:ℝ)^(p+1)*q i^k)/(s i):=div_le_div_of_nonneg_right hb hs0.le
        _=((k:ℝ)^(p+1))*(q i^k/(s i)):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (Hrat.trans (le_add_of_nonneg_left (by positivity))) (by positivity)

end Lauritzen
