import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

def tau (n:ℕ) : ℕ := n.divisors.card
def val (n:ℕ) : ℕ := n.factorization 2
def powTwo (n:ℕ) : Prop := n=2^(val n)
instance (n:ℕ) : Decidable (powTwo n) := by unfold powTwo; infer_instance
lemma tau_pos {n:ℕ} (hn:0<n) : 0<tau n := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
lemma tau_mul {m n:ℕ} (h:m.Coprime n) : tau (m*n)=tau m*tau n := h.card_divisors_mul
lemma tau_pp {p e:ℕ} (hp:p.Prime) : tau (p^e)=e+1 := by
  unfold tau; rw [←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hp]
@[simp] lemma val_pow_two (k:ℕ) : val (2^k)=k:=Nat.factorization_pow_self Nat.prime_two
@[simp] lemma powTwo_power (k:ℕ) : powTwo (2^k):=by simp [powTwo]
lemma val_mul {m n:ℕ} (hm:m≠0) (hn:n≠0) : val (m*n)=val m+val n := by simp [val,Nat.factorization_mul hm hn]
lemma powTwo_iff_exists (n:ℕ) : powTwo n ↔ ∃ k:ℕ,n=2^k := by
  constructor
  · intro h; exact ⟨val n,h⟩
  · rintro ⟨k,rfl⟩; exact powTwo_power k
lemma powTwo_mul {m n:ℕ} (hm:m≠0) (hn:n≠0) : powTwo (m*n) ↔ powTwo m ∧ powTwo n := by
  constructor
  · intro h
    obtain ⟨a,ha,Hm⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (show m∣2^(val (m*n)) by rw [←h]; exact dvd_mul_right m n)
    obtain ⟨b,hb,Hn⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (show n∣2^(val (m*n)) by rw [←h]; exact dvd_mul_left n m)
    exact ⟨(powTwo_iff_exists m).mpr ⟨a,Hm⟩,(powTwo_iff_exists n).mpr ⟨b,Hn⟩⟩
  · rintro ⟨h1,h2⟩; unfold powTwo at *; rw [val_mul hm hn,pow_add,←h1,←h2]

def a (z:ℂ) (n:ℕ) : ℂ := if n=0 then 0 else z^(val (tau n))
def f (z:ℂ) (n:ℕ) : ℂ := if n=0 then 0 else if powTwo (tau n) then z^(val (tau n)) else 0
lemma a_pp (z:ℂ) {p e:ℕ} (hp:p.Prime) : a z (p^e)=z^(val (e+1)):=by simp [a,hp.ne_zero,tau_pp hp]
lemma f_pp (z:ℂ) {p e:ℕ} (hp:p.Prime) : f z (p^e)=if powTwo (e+1) then z^(val (e+1)) else 0 :=by simp [f,hp.ne_zero,tau_pp hp]
lemma a_mul (z:ℂ) {m n:ℕ} (hc:m.Coprime n) : a z (m*n)=a z m*a z n := by
  by_cases hm:m=0
  · simp [hm,a]
  by_cases hn:n=0
  · simp [hn,a]
  have tm:tau m≠0:=(tau_pos (Nat.pos_of_ne_zero hm)).ne'
  have tn:tau n≠0:=(tau_pos (Nat.pos_of_ne_zero hn)).ne'
  simp [a,hm,hn,tau_mul hc,val_mul tm tn,pow_add]
lemma f_mul (z:ℂ) {m n:ℕ} (hc:m.Coprime n) : f z (m*n)=f z m*f z n := by
  by_cases hm:m=0
  · simp [hm,f]
  by_cases hn:n=0
  · simp [hn,f]
  have tm:tau m≠0:=(tau_pos (Nat.pos_of_ne_zero hm)).ne'
  have tn:tau n≠0:=(tau_pos (Nat.pos_of_ne_zero hn)).ne'
  simp only [f,hm,hn,mul_eq_zero,false_or,if_false,tau_mul hc,powTwo_mul tm tn,val_mul tm tn,pow_add]
  split_ifs <;> simp_all

-- All positive integers up to the exact integer cutoff x.
def index (x:ℕ) : Finset ℕ := Icc 1 x
def freq (x d:ℕ) : ℕ := ((index x).filter (fun n=>tau n=d)).card
def Ac (x k:ℕ) : ℕ := ((index x).filter (fun n=>val (tau n)=k)).card
def Fc (x k:ℕ) : ℕ := ((index x).filter (fun n=>tau n=2^k)).card
def Bc (x k:ℕ) : ℕ := ((index x).filter (fun n=>val (tau n)=k ∧ ¬powTwo (tau n))).card
def Mode (x d:ℕ) : Prop := ∀ j:ℕ, freq x j≤freq x d
lemma freq_power (x k:ℕ):freq x (2^k)=Fc x k:=rfl
lemma Fc_filter_eq (x k:ℕ): (index x).filter (fun n=>tau n=2^k)=(index x).filter (fun n=>val (tau n)=k ∧ powTwo (tau n)):=by
  ext n; simp only [mem_filter]; constructor
  · rintro ⟨h,hh⟩; rw [hh]; simp [h]
  · rintro ⟨h,hv,hp⟩; exact ⟨h,hv ▸ hp⟩
lemma Ac_split (x k:ℕ) : Ac x k=Fc x k+Bc x k:=by
  unfold Ac Fc Bc; rw [Fc_filter_eq x k]
  -- partition the finite fiber by whether the divisor-count is a power of two
  let S:Finset ℕ:=(index x).filter (fun n=>val (tau n)=k)
  have h1:S.filter (fun n=>powTwo (tau n))=(index x).filter (fun n=>val (tau n)=k ∧ powTwo (tau n)):=by ext n; simp [S,and_assoc]
  have h2:S.filter (fun n=>¬powTwo (tau n))=(index x).filter (fun n=>val (tau n)=k ∧ ¬powTwo (tau n)):=by ext n; simp [S,and_assoc]
  rw [←h1,←h2]; exact (card_filter_add_card_filter_not (s:=S) (p:=fun n=>powTwo (tau n))).symm
lemma freq_le_Ac (x d:ℕ) : freq x d≤Ac x (val d):=by
  apply Finset.card_le_card; intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1,by rw [hn.2]⟩
lemma freq_le_Bc (x d:ℕ) (h:¬powTwo d) : freq x d≤Bc x (val d):=by
  apply Finset.card_le_card; intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1,by rw [hn.2]; exact ⟨rfl,h⟩⟩
lemma freq_le_x (x d:ℕ):freq x d≤x :=by
  unfold freq index; exact (card_filter_le _ _).trans (by simp)
lemma mode_exists (x:ℕ):∃ d,Mode x d:=by
  have H:∃ d:ℕ,∀ j:ℕ,freq x j≤freq x d:=by
    let S:=Finset.range (x+1)
    have he:S.Nonempty:=⟨0,mem_range.mpr (by omega)⟩
    obtain ⟨k,hk,hmax⟩:=exists_max_image S (freq x) he
    refine ⟨k,fun j=>?_⟩
    by_cases hj:j≤x
    · exact hmax j (mem_range.mpr (by omega))
    · have hzero:freq x j=0:=by
        unfold freq; rw [card_eq_zero]; apply filter_eq_empty_iff.mpr
        intro n hn; have hn': n≤x:=(mem_Icc.mp hn).2
        exact fun h=>hj (h ▸ ((Nat.card_divisors_le_self n).trans hn'))
      rw [hzero]; exact Nat.zero_le _
  exact H

-- Real/complex polynomial generating functions of the actual finite sample.
def polyA (x:ℕ) : Polynomial ℂ := ∑ n∈index x,Polynomial.monomial (val (tau n)) 1
def polyF (x:ℕ) : Polynomial ℂ := ∑ n∈(index x).filter (fun n=>powTwo (tau n)),Polynomial.monomial (val (tau n)) 1
lemma polyA_coeff (x k:ℕ) : (polyA x).coeff k=(Ac x k:ℂ):=by
  unfold polyA Ac; rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial,←sum_filter]; simp
lemma polyF_coeff (x k:ℕ) : (polyF x).coeff k=(Fc x k:ℂ):=by
  unfold polyF Fc; rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial,←sum_filter]; rw [Fc_filter_eq x k]
  have he:((index x).filter (fun n=>powTwo (tau n))).filter (fun n=>val (tau n)=k)=(index x).filter (fun n=>val (tau n)=k ∧ powTwo (tau n)):=by ext n; simp [and_assoc,and_left_comm,and_comm]
  rw [he]; simp
lemma polyA_eval (z:ℂ) (x:ℕ) : (polyA x).eval z=∑n∈index x,a z n:=by
  unfold polyA; rw [Polynomial.eval_finsetSum]; apply sum_congr rfl; intro n hn; simp [a,show n≠0 by have:1≤n:=(mem_Icc.mp hn).1;omega]
lemma polyF_eval (z:ℂ) (x:ℕ) : (polyF x).eval z=∑n∈index x,f z n:=by
  unfold polyF; rw [Polynomial.eval_finsetSum, sum_filter]; apply sum_congr rfl; intro n hn
  simp [f,show n≠0 by have:1≤n:=(mem_Icc.mp hn).1;omega]
end DivisorMode
