import Grid
namespace Water
open scoped BigOperators
open Finset
theorem sum_blocks {A : Type*} [AddCommMonoid A] (N m : ℕ) (f : ℕ→A) :
    ∑ i ∈ range (N*m),f i = ∑ i ∈ range N,∑ j ∈ range m, f (i*m+j) := by
  induction N with
  | zero=>simp
  | succ N ih=>rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
theorem digit_row {m a b : ℕ} (hm : m=2 ∨ m=4) (f : ℕ→ℝ) :
    ∑ j ∈ range m, f (digit m a b j)=(m-1:ℕ)*f 0+f 1 := by
  rcases hm with rfl|rfl <;> by_cases h : a≤b <;>
    simp [digit,h,←not_le,sum_range_succ] <;> ring
noncomputable def avg (b : ℕ→Bool) (n : ℕ) (f : ℕ→ℝ) :=
  (∑ i ∈ range (P b n), f (lo b n i))/(P b n:ℝ)
theorem avg_mono (b : ℕ→Bool) (n : ℕ) {f g : ℕ→ℝ} (h : ∀ q<2^n,f q≤g q) :
    avg b n f≤avg b n g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i hi=>h _ (lo_bound b n i (mem_range.mp hi)))) (Nat.cast_nonneg _)
theorem avg_const (b : ℕ→Bool) (n : ℕ) (c : ℝ) : avg b n (fun _=>c)=c := by
  unfold avg
  simp [show (P b n:ℝ)≠0 by exact_mod_cast (P_pos b n).ne']
theorem avg_smul (b : ℕ→Bool) (n : ℕ) (c : ℝ) (f : ℕ→ℝ) :
    avg b n (fun q=>c*f q)=c*avg b n f := by unfold avg; rw [←mul_sum,mul_div_assoc]
theorem avg_add (b : ℕ→Bool) (n : ℕ) (f g : ℕ→ℝ) :
    avg b n (fun q=>f q+g q)=avg b n f+avg b n g := by
  unfold avg; rw [sum_add_distrib,add_div]
theorem avg_refine (b : ℕ→Bool) (n : ℕ) (f : ℕ→ℝ) :
    avg b (n+1) f=avg b n (fun q=>(((M b n-1:ℕ):ℝ)*f (2*q)+f (2*q+1))/(M b n:ℝ)) := by
  unfold avg
  rw [P,sum_blocks,Nat.cast_mul]
  have H : ∀ i∈range (P b n),
      (∑ j∈range (M b n), f (lo b (n+1) (i*M b n+j))) =
       ((M b n-1:ℕ):ℝ)*f (2*lo b n i)+f (2*lo b n i+1) := by
    intro i hi
    have e : (∑ j∈range (M b n), f (lo b (n+1) (i*M b n+j))) =
      ∑ j∈range (M b n), (fun d=>f (2*lo b n i+d)) (digit (M b n) (node b n i) (node b n (i+1)) j) := by
      apply sum_congr rfl; intro j hj
      rw [lo_child b n i j (mem_range.mp hi) (mem_range.mp hj)]
    rw [e]
    simpa using digit_row (a:=node b n i) (b:=node b n (i+1)) (M_cases b n) (fun d=>f (2*lo b n i+d))
  rw [sum_congr rfl H,←sum_div,div_div,mul_comm (M b n:ℝ)]
theorem avg_parent (b : ℕ→Bool) (n : ℕ) (f : ℕ→ℝ) :
    avg b (n+1) (fun q=>f (q/2))=avg b n f := by
  rw [avg_refine]
  congr 1
  funext q
  rw [show (2*q)/2=q by omega,show (2*q+1)/2=q by omega]
  have hm := M_pos b n
  have H : ((M b n-1:ℕ):ℝ)+1=(M b n:ℝ) := by exact_mod_cast (Nat.sub_add_cancel hm)
  have E : ((M b n-1:ℕ):ℝ)*f q+f q=(M b n:ℝ)*f q := by linear_combination H*f q
  rw [E,mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]
def uniform : ℕ→Bool := fun _=>false
theorem P_uniform (n : ℕ) : P uniform n=2^n := by induction n with
  | zero=>rfl
  | succ n ih=>simp [P,M,uniform,pow_succ,ih]
theorem node_uniform (n i : ℕ) : node uniform n i=i := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    rw [node,ih,ih]
    simp only [M,uniform,Bool.false_eq_true,if_false]
    unfold walk pattern
    have h : i%2<2 := Nat.mod_lt _ (by decide)
    have h' : 2*(i/2)+i%2=i := Nat.div_add_mod _ _
    split_ifs <;> omega
theorem avg_uniform (n : ℕ) (f : ℕ→ℝ) :
    avg uniform n f=(∑ i∈range (2^n), f i)/(2:ℝ)^n := by
  unfold avg lo
  simp [P_uniform,node_uniform]
end Water
