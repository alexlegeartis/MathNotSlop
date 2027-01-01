import Model
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Factorial.BigOperators

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

def localA (z:ℂ) (e:ℕ) : ℂ := z^(val (e+1))
def localF (z:ℂ) (e:ℕ) : ℂ := if powTwo (e+1) then localA z e else 0
lemma localA_zero (z:ℂ) : localA z 0=1 :=by simp [localA,val]
lemma localF_zero (z:ℂ) : localF z 0=1 :=by simp [localF,localA,val,powTwo]
lemma localA_one (z:ℂ) : localA z 1=z:=by change z^(val (2^1))=z; rw [val_pow_two,pow_one]
lemma localF_one (z:ℂ) : localF z 1=z:=by change (if powTwo (2^1) then localA z 1 else 0)=z; rw [if_pos (powTwo_power 1),localA_one]
lemma norm_localA {z:ℂ} (hz:‖z‖≤2) (e:ℕ) : ‖localA z e‖≤(e:ℝ)+1:=by
  unfold localA; rw [norm_pow]
  have H := Nat.le_of_dvd (by omega : 0<e+1) (show 2^(val (e+1))∣e+1 from Nat.ordProj_dvd (e+1) 2)
  exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans (by exact_mod_cast H)
lemma norm_localF {z:ℂ} (hz:‖z‖≤2) (e:ℕ) : ‖localF z e‖≤(e:ℝ)+1:=by
  unfold localF; split_ifs; exact norm_localA hz e; simp; positivity

-- Coefficient of u^l in (1-u)^z. The cancellation at l=1 is exact.
def negBinom (z:ℂ) (l:ℕ) : ℂ := (∏ i∈range l,((i:ℂ)-z))/(l.factorial:ℂ)
@[simp] lemma negBinom_zero (z:ℂ) : negBinom z 0=1:=by simp [negBinom]
@[simp] lemma negBinom_one (z:ℂ) : negBinom z 1= -z:=by simp [negBinom]
lemma norm_negBinom {z:ℂ} (hz:‖z‖≤2) (l:ℕ) : ‖negBinom z l‖≤(l:ℝ)+1:=by
  unfold negBinom; rw [norm_div,norm_prod]; simp only [Complex.norm_natCast]
  have h : ∏ i∈range l,((i:ℝ)+2)=((l+1).factorial:ℝ):=by
    induction l with
    | zero=>norm_num
    | succ l ih=>rw [prod_range_succ,ih,show l+1+1=l+1+1 by rfl,Nat.factorial_succ (l+1)]; push_cast; ring
  have H: ∏ i∈range l,‖(i:ℂ)-z‖≤∏ i∈range l,((i:ℝ)+2):=by
    apply prod_le_prod (fun _ _=>norm_nonneg _) (fun i hi=>?_)
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hz (i:ℝ))
  rw [h] at H
  apply (div_le_iff₀ (by positivity : 0<(l.factorial:ℝ))).mpr
  rw [Nat.factorial_succ] at H; push_cast at H; exact H

def residual (L:ℂ→ℕ→ℂ) (z:ℂ) (e:ℕ) : ℂ := ∑ l∈range (e+1),negBinom z l*L z (e-l)
lemma res_zero (L:ℂ→ℕ→ℂ) (h:∀z,L z 0=1) (z:ℂ) : residual L z 0=1:=by simp [residual,h]
lemma res_one (L:ℂ→ℕ→ℂ) (h:∀z,L z 0=1) (h':∀z,L z 1=z) (z:ℂ) : residual L z 1=0:=by
  simp [residual,sum_range_succ,h,h']
lemma res_bound (L:ℂ→ℕ→ℂ) (hL:∀ z,‖z‖≤2→∀ e,‖L z e‖≤(e:ℝ)+1) {z:ℂ} (hz:‖z‖≤2) (e:ℕ) :
    ‖residual L z e‖≤((e:ℝ)+1)^3:=by
  unfold residual
  calc
    _≤∑ l∈range (e+1),‖negBinom z l*L z (e-l)‖ := norm_sum_le _ _
    _≤∑ _l∈range (e+1),((e:ℝ)+1)^2:=by
      apply sum_le_sum; intro l hl; rw [norm_mul]
      have hle:l≤e:=by have:=mem_range.mp hl;omega
      have H1:‖negBinom z l‖≤(e:ℝ)+1:=(norm_negBinom hz l).trans (by exact_mod_cast Nat.succ_le_succ hle)
      have H2:‖L z (e-l)‖≤(e:ℝ)+1:=(hL z hz (e-l)).trans (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le e l))
      simpa only [pow_two] using mul_le_mul H1 H2 (norm_nonneg _) (by positivity : 0≤(e:ℝ)+1)
    _=_:=by simp [pow_succ]; ring

def b (L:ℂ→ℕ→ℂ) (z:ℂ) (n:ℕ) : ℂ := if n=0 then 0 else ∏ p∈n.primeFactors,residual L z (n.factorization p)
lemma b_one (L:ℂ→ℕ→ℂ) (z:ℂ):b L z 1=1:=by simp [b]
lemma b_mul (L:ℂ→ℕ→ℂ) (z:ℂ) {m n:ℕ} (h:m.Coprime n): b L z (m*n)=b L z m*b L z n:=by
  by_cases hm:m=0
  · simp [b,hm]
  by_cases hn:n=0
  · simp [b,hn]
  simp only [b,hm,hn,mul_eq_zero,false_or,if_false,Nat.primeFactors_mul hm hn,Nat.factorization_mul hm hn,Finsupp.add_apply]
  have hd:Disjoint m.primeFactors n.primeFactors:=by
    apply Finset.disjoint_left.mpr; intro p hp hq
    have H:=Nat.prime_of_mem_primeFactors hp
    have hm':p∣m:=Nat.dvd_of_mem_primeFactors hp
    have hn':p∣n:=Nat.dvd_of_mem_primeFactors hq
    exact H.not_dvd_one (h ▸ Nat.dvd_gcd hm' hn')
  rw [prod_union hd]
  congr 1
  · apply prod_congr rfl; intro p hp
    have he:p∉n.primeFactors:=Finset.disjoint_left.mp hd hp
    have hzero:n.factorization p=0:=by rw [←Nat.support_factorization] at he; exact Finsupp.notMem_support_iff.mp he
    rw [hzero,add_zero]
  · apply prod_congr rfl; intro p hp
    have he:p∉m.primeFactors:=Finset.disjoint_left.mp hd.symm hp
    have hzero:m.factorization p=0:=by rw [←Nat.support_factorization] at he; exact Finsupp.notMem_support_iff.mp he
    rw [hzero,zero_add]
lemma b_pp (L:ℂ→ℕ→ℂ) (h:∀z,L z 0=1) (z:ℂ) {p e:ℕ} (hp:p.Prime) : b L z (p^e)=residual L z e:=by
  by_cases he:e=0
  · simp [he,b_one,res_zero L h]
  simp [b,hp.ne_zero,Nat.primeFactors_pow p he,hp.primeFactors,hp.factorization_self]
end DivisorMode
