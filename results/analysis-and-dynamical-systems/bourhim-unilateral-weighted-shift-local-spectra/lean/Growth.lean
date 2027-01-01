import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Set Filter Finset
open scoped Topology
namespace Bourhim
noncomputable section

/-- Positive exponential majorants, equivalently the upper nth-root growth rate. -/
def ExpBound (a : ℕ→ℝ) (t : ℝ) : Prop := 0<t ∧ ∃ C>0, ∀ n, a n≤C*t^n
def rate (a : ℕ→ℝ) : ℝ := sInf {t : ℝ | ExpBound a t}
def RateGood (a : ℕ→ℝ) : Prop := ∃ t, ExpBound a t
lemma rate_bdd (a : ℕ→ℝ) : BddBelow {t:ℝ | ExpBound a t} :=
  ⟨0,fun _ ht=>ht.1.le⟩
lemma rate_nonneg {a : ℕ→ℝ} (ha : RateGood a) : 0≤rate a :=
  le_csInf ha (fun _ ht=>ht.1.le)
lemma rate_le {a : ℕ→ℝ} {t : ℝ} (h : ExpBound a t) : rate a≤t :=
  csInf_le (rate_bdd a) h
lemma exp_bound_mono {a : ℕ→ℝ} {t s : ℝ} (h : ExpBound a t) (hts : t≤s) : ExpBound a s := by
  obtain ⟨ht,C,hC,h⟩ := h
  exact ⟨ht.trans_le hts,C,hC,fun n=>(h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts n) hC.le)⟩
lemma exp_bound_gt {a : ℕ→ℝ} (ha : RateGood a) {t : ℝ} (ht : rate a<t) : ExpBound a t := by
  obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt ha ht
  exact exp_bound_mono hs hst.le
lemma rate_mono {a b : ℕ→ℝ} (ha : RateGood a) (hb : RateGood b)
    (h : ∀ n,a n≤b n) : rate a≤rate b := by
  apply le_csInf hb
  intro t ht
  obtain ⟨hp,C,hC,H⟩ := ht
  exact rate_le ⟨hp,C,hC,fun n=>(h n).trans (H n)⟩

lemma exp_bound_of_eventual {a : ℕ→ℝ} {t : ℝ} (ht : 0<t)
    (h : ∀ᶠ n in atTop,a n≤t^n) : ExpBound a t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let f : ℕ→ℝ := fun n=>a n/t^n
  obtain ⟨C,hC⟩ := (Set.Finite.bddAbove ((Finset.range N).finite_toSet.image f))
  refine ⟨ht,max 1 C,by positivity,?_⟩
  intro n
  by_cases hn : N≤n
  · have H := hN _ hn
    exact H.trans (by
      conv_lhs => rw [← one_mul (t^n)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le _))
  · have hh : a n/t^n≤C := hC ⟨n,Finset.mem_range.mpr (by omega),rfl⟩
    exact (div_le_iff₀ (pow_pos ht _)).mp (hh.trans (le_max_right _ _))

lemma frequently_gt {a : ℕ→ℝ} {t : ℝ} (ht : 0<t) (h : t<rate a) :
    ∃ᶠ n in atTop,t^n<a n := by
  by_contra hn
  have he : ∀ᶠ n in atTop,a n≤t^n := by simpa only [not_frequently,not_lt] using hn
  exact (not_le_of_gt h) (rate_le (exp_bound_of_eventual ht he))

lemma eventual_exp {a : ℕ→ℝ} (ha : RateGood a) {t : ℝ} (ht : rate a<t) :
    ∀ᶠ n in atTop,a n≤t^n := by
  obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt ha ht
  obtain ⟨hs0,C,hC,H⟩ := hs
  have hratio : 1<t/s := (lt_div_iff₀ hs0).mpr (by simpa using hst)
  have he := (tendsto_pow_atTop_atTop_of_one_lt hratio).eventually (eventually_ge_atTop C)
  filter_upwards [he] with n hn
  apply (H n).trans
  have hh := mul_le_mul_of_nonneg_right hn (pow_nonneg hs0.le n)
  rwa [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hs0.ne')] at hh

def root (a : ℕ→ℝ) (n : ℕ) : ℝ := (a n)^(1/(n:ℝ))
lemma root_nonneg {a : ℕ→ℝ} (ha : ∀ n,0≤a n) (n : ℕ) : 0≤root a n := Real.rpow_nonneg (ha n) _
lemma root_le_iff {a : ℕ→ℝ} (ha : ∀ n,0≤a n) {n : ℕ} (hn : 0<n)
    {t : ℝ} (ht : 0≤t) : root a n≤t ↔ a n≤t^n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have E : (t^n)^(1/(n:ℝ))=t := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht]
    have H : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
    rw [H,Real.rpow_one]
  rw [← Real.rpow_le_rpow_iff (ha n) (pow_nonneg ht n) (one_div_pos.mpr hn'),E]
  rfl

theorem rate_limsup {a : ℕ→ℝ} (ha : ∀ n,0≤a n) (hg : RateGood a) :
    rate a=limsup (root a) atTop := by
  have h0 : ∀ᶠ n in atTop,0≤root a n := Eventually.of_forall (root_nonneg ha)
  have hl : IsBoundedUnder (·≥·) atTop (root a) := ⟨0,h0⟩
  have hc : IsCoboundedUnder (·≤·) atTop (root a) := hl.isCoboundedUnder_le
  have he (t : ℝ) (ht : rate a<t) : ∀ᶠ n in atTop,root a n≤t := by
    have ht0 := (rate_nonneg hg).trans_lt ht
    filter_upwards [eventual_exp hg ht,eventually_gt_atTop (0:ℕ)] with n hn hn0
    exact (root_le_iff ha hn0 ht0.le).mpr hn
  have hb : IsBoundedUnder (·≤·) atTop (root a) := ⟨rate a+1,he _ (by linarith)⟩
  apply le_antisymm
  · apply le_limsup_of_le hb
    intro b hb'
    have hb0 : 0≤b := by
      obtain ⟨n,hn,hn'⟩ := (h0.and hb').exists
      exact hn.trans hn'
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    have ht0 := hb0.trans_lt ht
    apply rate_le (exp_bound_of_eventual ht0 ?_)
    filter_upwards [hb',eventually_gt_atTop (0:ℕ)] with n h hn
    exact (root_le_iff ha hn ht0.le).mp (h.trans ht.le)
  · exact (limsup_le_iff' hc hb).mpr he
end
end Bourhim
