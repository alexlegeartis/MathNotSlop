import GlobalRadius
import SD
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

-- Classical normal convergence theorems, in their usual general form.
-- Nagel, Complex Analysis (2012), Lem. 3.18 and Th.10.5, and Cauchy formula
-- for derivatives. Norm bounds on every integer disk imply on every compact.
def NormalSeriesPrior : Prop := ∀ (f:ℕ→ℂ→ℂ), (∀ n,Differentiable ℂ (f n)) →
    (∀ M:ℕ,∃ d:ℕ→ℝ,Summable d ∧ ∀ n z,‖z‖≤M→‖f n z‖≤d n) →
    Differentiable ℂ (fun z=>∑' n,f n z) ∧
    ∀ z:ℂ,Summable (fun n=>‖deriv (f n) z‖) ∧ deriv (fun z=>∑' n,f n z) z=∑' n,deriv (f n) z

def NormalProductPrior : Prop := ∀ g:Nat.Primes→ℂ→ℂ, (∀ p,Differentiable ℂ (g p)) →
    (∀ M:ℕ,∃ d:Nat.Primes→ℝ,Summable d ∧ ∀ p z,‖z‖≤M→‖g p z-1‖≤d p) →
    Differentiable ℂ (fun z=>∏' p,g p z) ∧ (∀ z,HasProd (fun p=>g p z) (∏' p,g p z)) ∧
    ∀ z,(∀ p,g p z≠0)→(∏' p,g p z)≠0 ∧ Summable (fun p=>‖deriv (g p) z/g p z‖) ∧
      deriv (fun z=>∏' p,g p z) z/(∏' p,g p z)=∑' p,deriv (g p) z/g p z

-- Newton's generalized binomial series (e.g. DLMF 4.6.7), here for
-- real q∈[0,1); the branch is exp(z log(1−q)).
def BinomialPrior : Prop := ∀ z:ℂ,∀ q:ℝ,0≤q→q<1→
    (∑' e:ℕ,negBinom z e*(q:ℂ)^e)=Complex.exp (z*(Real.log (1-q):ℂ))

lemma summable_weight_poly (M:ℕ) {q:ℝ} (hq0:0≤q) (hq1:q<1) : Summable (fun e:ℕ=>((e:ℝ)+1)^M*q^e):=by
  by_cases hq:q=0
  · subst q; apply summable_of_ne_finset_zero (s:={0}); intro n hn; simp [show n≠0 from notMem_singleton.mp hn]
  have H:=summable_pow_mul_geometric_of_norm_lt_one M (r:=q) (by rwa [Real.norm_eq_abs,abs_of_nonneg hq0])
  have HH:=((summable_nat_add_iff 1).2 H).div_const q
  apply HH.congr; intro n; rw [pow_succ q n]; push_cast; field_simp [hq]

lemma local_norm_sum (L:ℂ→ℕ→ℂ) (hL:∀ M:ℕ,∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M)
    (p:Nat.Primes) : ∀ M:ℕ,∃ d:ℕ→ℝ,Summable d ∧ ∀ e z,‖z‖≤(M:ℝ)→‖L z e/(p.val:ℂ)^e‖≤d e:=by
  intro M
  let q:ℝ:=1/(p.val:ℝ)
  have hp:(1:ℝ)<p.val:=by exact_mod_cast p.property.one_lt
  have hq0:0≤q:=by unfold q; positivity
  have hq1:q<1:= (div_lt_one (by positivity)).mpr hp
  refine ⟨fun e=>((e:ℝ)+1)^M*q^e,summable_weight_poly M hq0 hq1,?_⟩
  intro e z hz; rw [norm_div,norm_pow,Complex.norm_natCast]; change ‖L z e‖/(p.val:ℝ)^e≤((e:ℝ)+1)^M*(1/(p.val:ℝ))^e; rw [div_pow,one_pow,mul_one_div]
  exact div_le_div_of_nonneg_right (hL M z hz e) (by positivity)

lemma localFactor_entire (ns:NormalSeriesPrior) (L:ℂ→ℕ→ℂ)
    (hL:∀ M:ℕ,∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M)
    (hd:∀ e,Differentiable ℂ (fun z=>L z e)) (p:Nat.Primes) : Differentiable ℂ (localFactor L p):=by
  obtain ⟨H,_⟩:=ns (fun e z=> L z e/(p.val:ℂ)^e) (fun e=>(hd e).div_const _) (local_norm_sum L hL p)
  unfold localFactor; exact (by fun_prop : Differentiable ℂ (fun z=>Complex.exp (z*(Real.log (1-1/(p.val:ℝ)):ℂ)))).mul H

-- The canceled local coefficient series is exactly the original factor.
lemma localFactor_res (bin:BinomialPrior) (L:ℂ→ℕ→ℂ)
    (hL:∀ M:ℕ,∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M)
    (p:Nat.Primes) (z:ℂ) : localFactor L p z=∑' e:ℕ,residual L z e/(p.val:ℂ)^e:=by
  obtain ⟨M,hM⟩:=exists_nat_ge ‖z‖
  let q:ℝ:=1/(p.val:ℝ)
  have hp:(1:ℝ)<p.val:=by exact_mod_cast p.property.one_lt
  have hq0:0≤q:=by unfold q; positivity
  have hq1:q<1:=(div_lt_one (by positivity)).mpr hp
  obtain ⟨d,hd,hb⟩:=local_norm_sum L hL p M
  have hg:Summable (fun e:ℕ=>‖L z e/(p.val:ℂ)^e‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun e=>hb e z hM) hd
  have hb':Summable (fun e:ℕ=>‖negBinom z e/(p.val:ℂ)^e‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (summable_weight_poly M hq0 hq1)
    intro e; rw [norm_div,norm_pow,Complex.norm_natCast]; change ‖negBinom z e‖/(p.val:ℝ)^e≤((e:ℝ)+1)^M*(1/(p.val:ℝ))^e; rw [div_pow,one_pow,mul_one_div]
    exact div_le_div_of_nonneg_right (negRadius hM e) (by positivity)
  have H:=tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb' hg
  have Hbin:Complex.exp (z*(Real.log (1-1/(p.val:ℝ)):ℂ))=∑' e:ℕ,negBinom z e/(p.val:ℂ)^e:=by
    rw [←bin z q hq0 hq1]; unfold q; push_cast; simp [div_pow,div_eq_mul_inv]
  unfold localFactor; rw [Hbin,H]; apply tsum_congr; intro e
  unfold residual; rw [Finset.sum_div]; apply sum_congr rfl; intro l hl
  rw [div_mul_div_comm,←pow_add,Nat.add_sub_of_le (by have:=mem_range.mp hl;omega)]

lemma local_res_tail_bound (bin:BinomialPrior) (L:ℂ→ℕ→ℂ)
    (h0:∀z,L z 0=1) (h1:∀z,L z 1=z)
    (hL:∀ M:ℕ,∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M) :
    ∀ M:ℕ,∃ D:ℝ,0≤D ∧ ∀ p:Nat.Primes,∀ z,‖z‖≤(M:ℝ)→
      ‖localFactor L p z-1‖≤D*(p.val:ℝ)^(-(3/2):ℝ):=by
  intro M; obtain ⟨D,hD,H⟩:=polyTail (M+M+1)
  refine ⟨D,hD,?_⟩; intro p z hz
  let q:ℝ:=(p.val:ℝ)^(-(3/4):ℝ)
  obtain ⟨hq0,hq1⟩:=q_bound p.property
  obtain ⟨hs,ht⟩:=H q hq0 hq1
  let g:=fun e:ℕ=>if e<2 then (0:ℂ) else residual L z e/(p.val:ℂ)^e
  have hp:(1:ℝ)<p.val:=by exact_mod_cast p.property.one_lt
  have hq:(1/(p.val:ℝ))≤q:=by
    unfold q; rw [one_div,←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num)
  have hb (e:ℕ):‖g e‖≤(if e<2 then 0 else ((e:ℝ)+1)^(M+M+1)*q^e):=by
    unfold g; split_ifs with he
    · simp
    · rw [norm_div,norm_pow,Complex.norm_natCast]
      calc
        _≤((e:ℝ)+1)^(M+M+1)/(p.val:ℝ)^e:=div_le_div_of_nonneg_right (resRadius L hz (hL M z hz) e) (by positivity)
        _=((e:ℝ)+1)^(M+M+1)*(1/(p.val:ℝ))^e:=by rw [div_pow,one_pow,mul_one_div]
        _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq e) (by positivity)
  have hg:=Summable.of_nonneg_of_le (fun e=>norm_nonneg (g e)) hb hs
  have hres: (fun e:ℕ=>residual L z e/(p.val:ℂ)^e)=(fun e:ℕ=>(if e=0 then (1:ℂ) else 0)+g e):=by
    funext e; by_cases he:e=0
    · simp [he,g,res_zero L h0]
    by_cases he':e=1
    · simp [he',g,res_one L h0 h1]
    simp only [he,if_false,zero_add,g,if_neg (show ¬e<2 by omega)]
  rw [localFactor_res bin L hL p z,hres,Summable.tsum_add (hasSum_ite_eq 0 (1:ℂ)).summable hg.of_norm,tsum_ite_eq,add_sub_cancel_left]
  have Hbound:‖∑' e,g e‖≤D*q^2:=(norm_tsum_le_tsum_norm hg).trans ((hg.tsum_le_tsum hb hs).trans ht)
  have he:q^2=(p.val:ℝ)^(-(3/2):ℝ):=by unfold q; rw [←Real.rpow_mul_natCast (by positivity : 0≤(p.val:ℝ))]; norm_num
  rwa [he] at Hbound

lemma normal_product (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior) (L:ℂ→ℕ→ℂ)
    (h0:∀z,L z 0=1) (h1:∀z,L z 1=z)
    (hL:∀ M:ℕ,∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M)
    (hd:∀ e,Differentiable ℂ (fun z=>L z e)) :
    Differentiable ℂ (fun z=>∏' p:Nat.Primes,localFactor L p z) ∧
    (∀ z,HasProd (fun p=>localFactor L p z) (∏' p,localFactor L p z)) ∧
    ∀ z,(∀ p,localFactor L p z≠0)→(∏' p,localFactor L p z)≠0 ∧
      Summable (fun p=>‖deriv (localFactor L p) z/localFactor L p z‖) ∧
      deriv (fun z=>∏' p:Nat.Primes,localFactor L p z) z/(∏' p,localFactor L p z)=∑' p,deriv (localFactor L p) z/localFactor L p z := by
  apply np (fun p=>localFactor L p) (localFactor_entire ns L hL hd)
  intro M; obtain ⟨D,hD,H⟩:=local_res_tail_bound bin L h0 h1 hL M
  refine ⟨fun p=>D*(p.val:ℝ)^(-(3/2):ℝ),?_ ,H⟩
  have hs:Summable (fun n:ℕ=>(n:ℝ)^(-(3/2):ℝ)):=(Real.summable_nat_rpow).mpr (by norm_num)
  exact (hs.subtype (fun n:ℕ=>n.Prime)).mul_left D
lemma localA_diff (e:ℕ):Differentiable ℂ (fun z=>localA z e):=by unfold localA; fun_prop
lemma localF_diff (e:ℕ):Differentiable ℂ (fun z=>localF z e):=by unfold localF; split_ifs; exact localA_diff e; fun_prop
lemma A_entire (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior) : Differentiable ℂ A:=by
  have H := (normal_product ns np bin localA localA_zero localA_one (fun _ _ hz e=>localRadius hz e) localA_diff).1
  unfold A limitFactor; simp only [div_eq_mul_inv]; exact H.mul Complex.differentiable_one_div_Gamma
lemma F_entire (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior) : Differentiable ℂ F:=by
  have H := (normal_product ns np bin localF localF_zero localF_one (fun _ _ hz e=>localF_radius hz e) localF_diff).1
  unfold F limitFactor; simp only [div_eq_mul_inv]; exact H.mul Complex.differentiable_one_div_Gamma
end DivisorMode
