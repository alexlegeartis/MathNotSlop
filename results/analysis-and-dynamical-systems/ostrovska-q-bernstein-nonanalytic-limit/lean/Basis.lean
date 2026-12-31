import Nodes
open Filter Set Finset
open scoped Topology BigOperators
noncomputable section
namespace QB

def qfact (q : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (q^(i+1)-1)
def qchoose (q : ℝ) (n k : ℕ) : ℝ := if k≤n then qfact q n/(qfact q k*qfact q (n-k)) else 0
def basis (q : ℝ) (n k : ℕ) (x : ℝ) : ℝ := qchoose q n k*x^k*∏ s ∈ range (n-k), (1-q^s*x)
def bern (q : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ range (n+1), f (node q n k)*basis q n k x
-- Ostrovska (2016), printed p.3, explicit partition of unity for n≥1; the n=0 case is immediate.
def PartitionUnity : Prop := ∀ q : ℝ, 1<q → ∀ n : ℕ, 0<n → ∀ x∈Icc (0:ℝ) 1, ∑ k ∈ range (n+1), basis q n k x=1

theorem fact_pos {q : ℝ} (hq : 1<q) (n : ℕ) : 0<qfact q n := by
  apply prod_pos
  intro i hi; exact hp q hq _ (by omega)

theorem fact_zero (q : ℝ) : qfact q 0=1 := by simp [qfact]
theorem fact_succ (q : ℝ) (n : ℕ) : qfact q (n+1)=qfact q n*(q^(n+1)-1) := by simp [qfact,prod_range_succ]

theorem choose_pos {q : ℝ} (hq : 1<q) {n k : ℕ} (h : k≤n) : 0<qchoose q n k := by
  rw [qchoose,if_pos h]; exact div_pos (fact_pos hq _) (mul_pos (fact_pos hq _) (fact_pos hq _))

theorem partition_all (U : PartitionUnity) {q : ℝ} (hq : 1<q) (n : ℕ) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    ∑ k ∈ range (n+1), basis q n k x=1 := by
  cases n with
  | zero => simp [basis,qchoose,qfact]
  | succ n => exact U q hq _ (by omega) x hx

def cm (q : ℝ) (n k m : ℕ) : ℝ := qchoose q k m/qchoose q n m

theorem cm_lt_index {q : ℝ} {n k m : ℕ} (h : k<m) : cm q n k m=0 := by simp [cm,qchoose,show ¬m≤k by omega]

theorem cm_zero {q : ℝ} (hq : 1<q) (n k : ℕ) : cm q n k 0=1 := by
  simp [cm,qchoose,fact_zero,ne_of_gt (fact_pos hq n),ne_of_gt (fact_pos hq k)]

theorem cm_diag {q : ℝ} (hq : 1<q) {n m : ℕ} (h : m≤n) : cm q n n m=1 := div_self (ne_of_gt (choose_pos hq h))

theorem cm_ratio {q : ℝ} (hq : 1<q) {n k m : ℕ} (hm : m≤k) (hk : k≤n) :
    cm q n k m = qfact q k * qfact q (n-m)/(qfact q n*qfact q (k-m)) := by
  unfold cm qchoose
  rw [if_pos hm,if_pos (le_trans hm hk)]
  field_simp [fun i => ne_of_gt (fact_pos hq i)]

theorem cm_step {q : ℝ} (hq : 1<q) {n k m : ℕ} (hm : m<k) (hk : k≤n) :
    cm q n k (m+1)=cm q n k m * ((q^k-q^m)/(q^n-q^m)) := by
  rw [cm_ratio hq (by omega) hk,cm_ratio hq hm.le hk]
  have hn : n-m=(n-(m+1))+1 := by omega
  have hK : k-m=(k-(m+1))+1 := by omega
  have hpn : q^n-q^m≠0 := ne_of_gt (sub_pos.mpr (pow_lt_pow_right₀ hq (by omega)))
  have hq0 : q≠0 := by linarith
  conv_rhs => rw [hn,hK,fact_succ,fact_succ]
  have A : q^n=q^m*q^(n-(m+1)+1) := by rw [←pow_add]; congr 1; omega
  have B : q^k=q^m*q^(k-(m+1)+1) := by rw [←pow_add]; congr 1; omega
  rw [A] at hpn
  rw [A,B]
  field_simp [fun i => ne_of_gt (fact_pos hq i),hpn,ne_of_gt (hp q hq _ (show 0<n-(m+1)+1 by omega)),ne_of_gt (hp q hq _ (show 0<k-(m+1)+1 by omega)),pow_ne_zero _ hq0]

theorem cm_prod {q : ℝ} (hq : 1<q) {n k m : ℕ} (hm : m≤k) (hk : k≤n) :
    cm q n k m = ∏ i ∈ range m, ((q^k-q^i)/(q^n-q^i)) := by
  induction m with
  | zero => simp [cm_zero hq]
  | succ m ih => rw [prod_range_succ,cm_step hq (by omega) hk,ih (by omega)]

theorem cm_basis {q : ℝ} (hq : 1<q) {n k m : ℕ} (hm : m≤k) (hk : k≤n) (x : ℝ) :
    cm q n k m * basis q n k x = x^m * basis q (n-m) (k-m) x := by
  rw [cm_ratio hq hm hk]
  unfold basis qchoose
  rw [if_pos hk,if_pos (by omega : k-m≤n-m)]
  have A : n-m-(k-m)=n-k := by omega
  rw [A]
  have X : x^m*x^(k-m)=x^k := by rw [←pow_add]; congr 1; omega
  rw [←X]
  field_simp [fun i => ne_of_gt (fact_pos hq i)]
  <;> ring

theorem mono_identity (U : PartitionUnity) {q : ℝ} (hq : 1<q) {n m : ℕ} (hm : m≤n)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : ∑ k ∈ range (n+1), cm q n k m * basis q n k x=x^m := by
  have H : n+1=m+(n-m+1) := by omega
  conv_lhs => rw [H,sum_range_add]
  have H0 : ∑ k ∈ range m, cm q n k m * basis q n k x=0 := by
    apply sum_eq_zero; intro k hk; rw [cm_lt_index (mem_range.mp hk),zero_mul]
  rw [H0,zero_add]
  have H1 : ∀ k∈range (n-m+1), cm q n (m+k) m*basis q n (m+k) x=x^m*basis q (n-m) k x := by
    intro k hk
    have Hk := mem_range.mp hk
    rw [cm_basis hq (by omega) (by omega),show m+k-m=k by omega]
  rw [sum_congr rfl H1,←mul_sum,partition_all U hq _ _ hx,mul_one]

end QB
