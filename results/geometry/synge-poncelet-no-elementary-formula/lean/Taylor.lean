import Leibniz
import Germ
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.Polynomial.Eval.Defs
open Filter Topology Polynomial
open scoped BigOperators
namespace Synge
noncomputable section
def tc (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0/(n.factorial:ℂ)
lemma tc_zero (f : ℂ → ℂ) : tc f 0 = f 0 := by simp [tc]
lemma tc_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc (fun w => f w+g w) n = tc f n+tc g n := by
  unfold tc
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]
lemma tc_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc (fun w => f w-g w) n = tc f n-tc g n := by
  unfold tc
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_div]
lemma tc_const_mul (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    tc (fun w => a*f w) n = a*tc f n := by
  unfold tc
  rw [iteratedDeriv_const_mul_field,mul_div_assoc]
lemma tc_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc (fun w => f w*g w) n = ∑ i ∈ Finset.range (n+1), tc f i*tc g (n-i) :=
  normalized_mul hf hg n
lemma tc_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0:ℂ)] g) (n : ℕ) :
    tc f n=tc g n := by
  unfold tc
  rw [h.iteratedDeriv_eq n]
lemma analytic_deleted_eq {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : f =ᶠ[𝓝[≠] (0:ℂ)] g) : f =ᶠ[𝓝 (0:ℂ)] g := by
  have hh : f 0=g 0 := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  exact near_of_deleted hh h
lemma tc_pow (h n : ℕ) : tc (fun w : ℂ => w^h) n = if n=h then 1 else 0 := by
  unfold tc
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs with he
  · subst n
    exact div_self (by exact_mod_cast Nat.factorial_ne_zero h)
  · simp
lemma tc_pow_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h n : ℕ) :
    tc (fun w => w^h*f w) n = if h≤n then tc f (n-h) else 0 := by
  have hh : AnalyticAt ℂ (fun w : ℂ => w^h) 0 := by fun_prop
  rw [tc_mul hh hf]
  simp_rw [tc_pow]
  by_cases hn : h≤n
  · rw [if_pos hn]
    rw [Finset.sum_eq_single h]
    · simp
    · intro i hi hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i≠h := by intro he; subst i; exact hn (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simp [hne]
lemma tc_scale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) (n : ℕ) :
    tc (fun w => f (a*w)) n = a^n*tc f n := by
  simp only [tc,jet_scale hf a n,mul_div_assoc]
lemma tc_const (a : ℂ) (n : ℕ) :
    tc (fun _ : ℂ => a) n = if n=0 then a else 0 := by
  cases n with
  | zero => simp [tc_zero]
  | succ n => simp [tc,iteratedDeriv_const]
def hasJets (F : ℂ → ℂ → ℂ) : Prop :=
  (∀ x, AnalyticAt ℂ (F x) 0) ∧ ∃ q : ℕ → ℂ[X], ∀ x n, tc (F x) n=(q n).eval x
lemma jets_independent {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : hasJets (fun _ => f) :=
  ⟨fun _ => hf,fun n => C (tc f n),by simp⟩
lemma jets_parameter : hasJets (fun x (_ : ℂ) => x) := by
  refine ⟨fun _ => analyticAt_const,fun n => if n=0 then X else 0,?_⟩
  intro x n
  rw [tc_const]
  by_cases hn : n=0 <;> simp [hn]
lemma jets_add {F G : ℂ → ℂ → ℂ} (hF : hasJets F) (hG : hasJets G) :
    hasJets (fun x w => F x w+G x w) := by
  obtain ⟨hF,p,hp⟩ := hF
  obtain ⟨hG,q,hq⟩ := hG
  refine ⟨fun x => (hF x).add (hG x),fun n => p n+q n,?_⟩
  intro x n
  rw [tc_add (hF x) (hG x),hp,hq,eval_add]
lemma jets_mul {F G : ℂ → ℂ → ℂ} (hF : hasJets F) (hG : hasJets G) :
    hasJets (fun x w => F x w*G x w) := by
  obtain ⟨hF,p,hp⟩ := hF
  obtain ⟨hG,q,hq⟩ := hG
  refine ⟨fun x => (hF x).mul (hG x),fun n => ∑ i ∈ Finset.range (n+1),p i*q (n-i),?_⟩
  intro x n
  rw [tc_mul (hF x) (hG x),eval_finsetSum]
  simp only [hp,hq,eval_mul]
end
end Synge
