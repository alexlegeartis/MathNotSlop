import StirlingP
import Weights
import Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
namespace PoweredCatalan
open Filter Topology Finset
open scoped BigOperators
noncomputable section

def base (j:ℕ) : ℝ := (j:ℝ)^j/(fac j)^2
def wt (j:ℕ) : ℝ := base j*L j
def T (d j:ℕ) : ℝ := base j*(j:ℝ)^d
lemma base_nonneg (j:ℕ) : 0≤base j := by unfold base; positivity
lemma T_nonneg (d j:ℕ) : 0≤T d j := mul_nonneg (base_nonneg j) (by positivity)
lemma wt_nonneg (j:ℕ) : 0≤wt j := mul_nonneg (base_nonneg _) (L_bounds _).1.le
lemma wt_pos (j:ℕ) (hj:0<j) : 0<wt j := by
  apply mul_pos _ (L_bounds _).1
  unfold base
  exact div_pos (pow_pos (by exact_mod_cast hj) _) (pow_pos (fac_pos _) _)
lemma exp_bound (j:ℕ) : (j:ℝ)^j/fac j ≤ Real.exp j := by
  have H := Real.summable_pow_div_factorial (j:ℝ)
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact H.le_tsum j (fun k _=>by positivity)
lemma T_bound (d j:ℕ) : T d j ≤ ((j:ℝ)^d*Real.exp j)/fac j := by
  have H:=mul_le_mul_of_nonneg_right (exp_bound j) (div_nonneg (show 0≤(j:ℝ)^d by positivity) (fac_pos j).le)
  calc
    _ = ((j:ℝ)^j/fac j)*((j:ℝ)^d/fac j) := by unfold T base; ring
    _ ≤ _ := H
    _ = _ := by ring
lemma exp_moment_sum (d:ℕ) : Summable (fun j:ℕ=>((j:ℝ)^d*Real.exp j)/fac j) := by
  apply (Real.summable_pow_div_factorial ((2:ℝ)^d*Real.exp 1)).of_nonneg_of_le (fun j=>div_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) (fac_pos _).le)
  intro j
  have H : (j:ℝ)≤(2:ℝ)^j := by exact_mod_cast (Nat.le_succ j).trans (one_add_le_pow2 j)
  have he : Real.exp (j:ℝ)=(Real.exp 1)^j := by rw [←Real.exp_nat_mul]; simp
  rw [mul_pow,he]
  apply div_le_div_of_nonneg_right _ (fac_pos _).le
  exact mul_le_mul_of_nonneg_right (by rw [←pow_mul,mul_comm d j,pow_mul];exact pow_le_pow_left₀ (by positivity : 0≤(j:ℝ)) H d) (by positivity)
lemma T_summable (d:ℕ) : Summable (T d) :=
  (exp_moment_sum d).of_nonneg_of_le (T_nonneg d) (T_bound d)
lemma moment_summable (d:ℕ) : Summable (fun j:ℕ=>wt j*(j:ℝ)^d) := by
  apply (T_summable d).of_nonneg_of_le (fun j=>mul_nonneg (wt_nonneg _) (by positivity))
  intro j
  have H:=mul_le_mul_of_nonneg_left (L_bounds j).2 (T_nonneg d j)
  simpa [T,wt,mul_assoc,mul_left_comm,mul_comm] using H

def tri : (Σ m:ℕ,Fin (m+1)) ≃ ℕ×ℕ where
  toFun p := (p.2.val,p.1-p.2.val)
  invFun p := ⟨p.1+p.2,⟨p.1,by omega⟩⟩
  left_inv p := by
    rcases p with ⟨m,j⟩
    have H:=j.isLt
    simp only
    have E:j.val+(m-j.val)=m:=by omega
    apply Sigma.ext E
    exact (Fin.heq_ext_iff (congrArg (fun x:ℕ=>x+1) E)).2 rfl
  right_inv p := by rcases p with ⟨j,l⟩; simp

def pairTerm (d:ℕ) (p:ℕ×ℕ) : ℝ :=
  T d p.1*((-1:ℝ)^p.2*Lterm p.1 p.2)
lemma pair_bound (d:ℕ) (p:ℕ×ℕ) : |pairTerm d p|≤T d p.1*(1/fac p.2) := by
  rw [pairTerm,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (T_nonneg _ _),abs_of_nonneg (Lterm_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (Lterm_bound _ _) (T_nonneg _ _)
lemma product_sum (A B : ℕ→ℝ) (ha : Summable A) (hb : Summable B)
    (pa : ∀ j,0≤A j) (pb : ∀ j,0≤B j) : Summable (fun p:ℕ×ℕ=> A p.1*B p.2) := by
  let F : ℕ×ℕ→ℝ := fun p=>A p.1*B p.2
  have Hf : 0≤F := fun p=>mul_nonneg (pa p.1) (pb p.2)
  apply (summable_prod_of_nonneg Hf).2
  refine ⟨fun j=>hb.mul_left (A j),?_⟩
  apply (ha.mul_right (∑' l,B l)).congr
  intro j
  exact (hb.tsum_mul_left (A j)).symm

lemma pair_sum (d:ℕ) : Summable (pairTerm d) := by
  apply Summable.of_abs
  have H:=product_sum (T d) (fun l=>1/fac l) (T_summable d) invfac_sum
    (T_nonneg d) (fun l=>div_nonneg (by norm_num) (fac_pos l).le)
  exact H.of_nonneg_of_le (fun p=>abs_nonneg _) (pair_bound d)
lemma row_term (d m:ℕ) (j:Fin (m+1)) :
    pairTerm d (tri ⟨m,j⟩)=((-1:ℝ)^(m-j.val)*(j.val:ℝ)^(m+d)/ (fac j.val*fac (m-j.val)))/fac m := by
  have hj:=j.isLt
  have he : j.val+(m-j.val)=m := by omega
  unfold pairTerm tri T base Lterm R
  simp only [Equiv.coe_fn_mk]
  rw [he]
  have hpow : (j.val:ℝ)^j.val*(j.val:ℝ)^d*(j.val:ℝ)^(m-j.val)=(j.val:ℝ)^(m+d) := by
    rw [←pow_add,←pow_add,show j.val+d+(m-j.val)=m+d by omega]
  rw [←hpow]
  field_simp [(fac_pos j.val).ne',(fac_pos (m-j.val)).ne',(fac_pos m).ne']
  <;> ring

theorem moment_identity (d:ℕ) : Q d 1=∑' j:ℕ,wt j*(j:ℝ)^d := by
  have hs : Summable (fun x:Σ m:ℕ,Fin (m+1)=>pairTerm d (tri x)) :=
    tri.summable_iff.mpr (pair_sum d)
  calc
    Q d 1 = ∑' m:ℕ, ∑' j:Fin (m+1), pairTerm d (tri ⟨m,j⟩) := by
      unfold Q
      apply tsum_congr; intro m
      rw [show 1+m=m+1 by omega,P_explicit,tsum_fintype,←Fin.sum_univ_eq_sum_range]
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j _
      exact (row_term d m j).symm
    _ = ∑' x:Σ m:ℕ,Fin (m+1),pairTerm d (tri x) := hs.tsum_sigma.symm
    _ = ∑' p:ℕ×ℕ,pairTerm d p := tri.tsum_eq _
    _ = ∑' j:ℕ, ∑' l:ℕ,pairTerm d (j,l) := (pair_sum d).tsum_prod
    _ = _ := by
      apply tsum_congr; intro j
      simp only [pairTerm,tsum_mul_left,L,T,wt]
      ring

lemma moment_hasSum (d:ℕ) : HasSum (fun j:ℕ=>wt j*(j:ℝ)^d) (b d) := by
  rw [b,moment_identity]
  exact (moment_summable d).hasSum
lemma b_pos (d:ℕ) : 0<b d := by
  rw [b,moment_identity]
  have hs := moment_summable d
  exact lt_of_lt_of_le (mul_pos (wt_pos 1 (by decide)) (by positivity))
    (hs.le_tsum 1 (fun j _=>mul_nonneg (wt_nonneg j) (by positivity)))
end
end PoweredCatalan
