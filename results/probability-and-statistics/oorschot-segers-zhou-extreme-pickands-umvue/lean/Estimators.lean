import KernelLaw

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Finset Set Real Filter
open scoped BigOperators Topology ENNReal
namespace Pickands
variable {Ω:Type*} [MeasurableSpace Ω]

lemma measurable_finsum {ι:Type*} (S:Finset ι) (f:ι→Ω→ℝ) (hf:∀ i∈S,Measurable (f i)):
    Measurable (fun x=>∑ i∈S,f i x):=by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (measurable_const : Measurable (fun _:Ω=>0:Ω→ℝ))
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi)))

def V (n:ℕ) (x:Sample n):ℝ:=pairSum n (fun i j=>h (x i) (x j))/(n.choose 2:ℝ)
def U (n:ℕ) (x:Sample n):ℝ:=tripleSum n (fun i j k=>K (x i) (x j) (x k))/(n.choose 3:ℝ)

lemma pairSum_meas {n:ℕ} (f:Fin n→Fin n→Ω→ℝ) (hf:∀ i j,Measurable (f i j)):
    Measurable (fun x=>pairSum n (fun i j=>f i j x)):=by
  unfold pairSum
  apply measurable_finsum; intro i hi
  apply measurable_finsum; intro j hj
  by_cases h:i<j
  · simpa [h] using hf i j
  · simp [h]

lemma tripleSum_meas {n:ℕ} (f:Fin n→Fin n→Fin n→Ω→ℝ) (hf:∀ i j k,Measurable (f i j k)):
    Measurable (fun x=>tripleSum n (fun i j k=>f i j k x)):=by
  unfold tripleSum
  apply measurable_finsum; intro i hi
  apply measurable_finsum; intro j hj
  apply measurable_finsum; intro k hk
  by_cases h:i<j ∧ j<k
  · simpa [h] using hf i j k
  · simp [h]

lemma V_meas (n:ℕ):Measurable (V n):=by
  have hm:Measurable (fun x:Sample n=>pairSum n (fun i j=>h (x i) (x j))):=by
    apply pairSum_meas (n:=n)
    intro i j
    unfold h
    fun_prop
  exact hm.div_const _

lemma U_meas (n:ℕ):Measurable (U n):=by
  have hm:Measurable (fun x:Sample n=>tripleSum n (fun i j k=>K (x i) (x j) (x k))):=by
    apply tripleSum_meas (n:=n)
    intro i j k
    simp only [K,Kord,mid,high,low]
    fun_prop
  exact hm.div_const _

lemma pairSum_L2 {μ:Measure Ω} {n:ℕ} (f:Fin n→Fin n→Ω→ℝ)
    (hf:∀ i j,i<j→L2 μ (f i j)):L2 μ (fun x=>pairSum n (fun i j=>f i j x)):=by
  unfold pairSum
  apply L2.finset_sum; intro i hi
  apply L2.finset_sum; intro j hj
  by_cases h:i<j
  · simpa [h] using hf i j h
  · simpa [h] using L2.zero μ

lemma tripleSum_L2 {μ:Measure Ω} {n:ℕ} (f:Fin n→Fin n→Fin n→Ω→ℝ)
    (hf:∀ i j k,i<j→j<k→L2 μ (f i j k)):L2 μ (fun x=>tripleSum n (fun i j k=>f i j k x)):=by
  unfold tripleSum
  apply L2.finset_sum; intro i hi
  apply L2.finset_sum; intro j hj
  apply L2.finset_sum; intro k hk
  by_cases h:i<j ∧ j<k
  · simpa [h] using hf i j k h.1 h.2
  · simpa [h] using L2.zero μ

lemma mean_pairSum {μ:Measure Ω} {n:ℕ} (f:Fin n→Fin n→Ω→ℝ)
    (hf:∀ i j,i<j→L2 μ (f i j)):
    mean μ (fun x=>pairSum n (fun i j=>f i j x))=pairSum n (fun i j=>mean μ (f i j)):=by
  unfold pairSum
  have hterm (i j:Fin n):L2 μ (fun x=>if i<j then f i j x else 0):=by
    by_cases h:i<j
    · simpa [h] using hf i j h
    · simpa [h] using L2.zero μ
  rw [mean_finset_sum univ _ (fun i hi=>(L2.finset_sum univ _ (fun j hj=>hterm i j)).1)]
  apply sum_congr rfl
  intro i hi
  rw [mean_finset_sum univ _ (fun j hj=>(hterm i j).1)]
  apply sum_congr rfl
  intro j hj
  by_cases h:i<j <;> simp [h,mean]

lemma mean_tripleSum {μ:Measure Ω} {n:ℕ} (f:Fin n→Fin n→Fin n→Ω→ℝ)
    (hf:∀ i j k,i<j→j<k→L2 μ (f i j k)):
    mean μ (fun x=>tripleSum n (fun i j k=>f i j k x))=tripleSum n (fun i j k=>mean μ (f i j k)):=by
  unfold tripleSum
  have hterm (i j k:Fin n):L2 μ (fun x=>if i<j ∧ j<k then f i j k x else 0):=by
    by_cases h:i<j ∧ j<k
    · simpa [h] using hf i j k h.1 h.2
    · simpa [h] using L2.zero μ
  have hinner (i j:Fin n):L2 μ (fun x=>∑ k:Fin n,if i<j ∧ j<k then f i j k x else 0):=
    L2.finset_sum univ _ (fun k hk=>hterm i j k)
  have houter (i:Fin n):L2 μ (fun x=>∑ j:Fin n,∑ k:Fin n,if i<j ∧ j<k then f i j k x else 0):=
    L2.finset_sum univ _ (fun j hj=>hinner i j)
  rw [mean_finset_sum univ _ (fun i hi=>(houter i).1)]
  apply sum_congr rfl
  intro i hi
  rw [mean_finset_sum univ _ (fun j hj=>(hinner i j).1)]
  apply sum_congr rfl
  intro j hj
  rw [mean_finset_sum univ _ (fun k hk=>(hterm i j k).1)]
  apply sum_congr rfl
  intro k hk
  by_cases h:i<j ∧ j<k <;> simp [h,mean]

lemma mean_pairSum_const {μ:Measure Ω} {n:ℕ} (f:Fin n→Fin n→Ω→ℝ)
    (a:ℝ) (hf:∀ i j,i<j→L2 μ (f i j) ∧ mean μ (f i j)=a):
    mean μ (fun x=>pairSum n (fun i j=>f i j x))=(n.choose 2:ℝ)*a:=by
  rw [mean_pairSum _ (fun i j h=>(hf i j h).1),←pairSum_const n a]
  unfold pairSum
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  by_cases h:i<j
  · simp [h,(hf i j h).2]
  · simp [h]

lemma mean_tripleSum_const {μ:Measure Ω} {n:ℕ} (f:Fin n→Fin n→Fin n→Ω→ℝ)
    (a:ℝ) (hf:∀ i j k,i<j→j<k→L2 μ (f i j k) ∧ mean μ (f i j k)=a):
    mean μ (fun x=>tripleSum n (fun i j k=>f i j k x))=(n.choose 3:ℝ)*a:=by
  rw [mean_tripleSum _ (fun i j k hij hjk=>(hf i j k hij hjk).1),←tripleSum_const n a]
  unfold tripleSum
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro k hk
  by_cases h:i<j ∧ j<k
  · simp [h,(hf i j k h.1 h.2).2]
  · simp [h]

lemma V_coupled_L2 (E:KnownExp) (n:ℕ) (γ:ℝ):L2 (expSample n) (V n∘couple γ):=by
  have hh:=pairSum_L2 (μ:=expSample n) (n:=n) (fun i j=>pairF γ i j) (fun i j hij=>(pair_kernel E γ hij.ne).1)
  simpa [V,couple,pairF,Function.comp_def,div_eq_mul_inv,mul_comm] using hh.smul ((n.choose 2:ℝ)⁻¹)

lemma U_coupled_L2 (E:KnownExp) (n:ℕ) (γ:ℝ):L2 (expSample n) (U n∘couple γ):=by
  have hh:=tripleSum_L2 (μ:=expSample n) (n:=n) (fun i j k=>tripleF γ i j k)
    (fun i j k hij hjk=>(triple_kernel E γ hij.ne (hij.trans hjk).ne hjk.ne).1)
  simpa [U,couple,tripleF,Function.comp_def,div_eq_mul_inv,mul_comm] using hh.smul ((n.choose 3:ℝ)⁻¹)

/-- Globally unbiased, finite-variance estimators under the actual
standard-GP iid sample for EVERY real shape. -/
def Unbiased (n:ℕ) (f:Sample n→ℝ):Prop :=
  Measurable f ∧ ∀ γ:ℝ,L2 (gpSample n γ) f ∧ mean (gpSample n γ) f=γ

theorem V_unbiased (E:KnownExp) {n:ℕ} (hn:3≤n):Unbiased n (V n):=by
  refine ⟨V_meas n,?_⟩
  intro γ
  refine ⟨(L2.map_iff (measurable_couple n γ) (V_meas n) (gp_coupling E n γ)).mp (V_coupled_L2 E n γ),?_⟩
  rw [←mean_map (measurable_couple n γ) (V_meas n) (gp_coupling E n γ)]
  change mean (expSample n) (fun x=>pairSum n (fun i j=>pairF γ i j x)/(n.choose 2:ℝ))=γ
  rw [show (fun x:Sample n=>pairSum n (fun i j=>pairF γ i j x)/(n.choose 2:ℝ))=
    (fun x=>(n.choose 2:ℝ)⁻¹*pairSum n (fun i j=>pairF γ i j x)) by funext x; ring,
    mean_smul,mean_pairSum_const _ γ (fun i j hij=>pair_kernel E γ hij.ne)]
  field_simp [(choose2_pos hn).ne']

theorem U_unbiased (E:KnownExp) {n:ℕ} (hn:3≤n):Unbiased n (U n):=by
  refine ⟨U_meas n,?_⟩
  intro γ
  refine ⟨(L2.map_iff (measurable_couple n γ) (U_meas n) (gp_coupling E n γ)).mp (U_coupled_L2 E n γ),?_⟩
  rw [←mean_map (measurable_couple n γ) (U_meas n) (gp_coupling E n γ)]
  change mean (expSample n) (fun x=>tripleSum n (fun i j k=>tripleF γ i j k x)/(n.choose 3:ℝ))=γ
  rw [show (fun x:Sample n=>tripleSum n (fun i j k=>tripleF γ i j k x)/(n.choose 3:ℝ))=
    (fun x=>(n.choose 3:ℝ)⁻¹*tripleSum n (fun i j k=>tripleF γ i j k x)) by funext x; ring,
    mean_smul,mean_tripleSum_const _ γ (fun i j k hij hjk=>triple_kernel E γ hij.ne (hij.trans hjk).ne hjk.ne)]
  field_simp [(choose3_pos hn).ne']

#print axioms V_unbiased
#print axioms U_unbiased
end Pickands
