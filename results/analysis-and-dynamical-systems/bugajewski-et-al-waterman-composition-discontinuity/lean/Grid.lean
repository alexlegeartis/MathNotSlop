import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic
namespace Water
open Set Filter
open scoped Topology
def M (b : ℕ→Bool) (n : ℕ) : ℕ := if b n then 4 else 2
theorem M_cases (b : ℕ→Bool) (n : ℕ) : M b n=2 ∨ M b n=4 := by unfold M; split <;> simp
theorem M_pos (b : ℕ→Bool) (n : ℕ) : 0<M b n := by rcases M_cases b n with h|h <;> simp [h]
def P (b : ℕ→Bool) : ℕ→ℕ
  | 0=>1
  | n+1=>P b n * M b n
theorem P_pos (b : ℕ→Bool) (n : ℕ) : 0<P b n := by
  induction n with
  | zero=>simp [P]
  | succ n ih=>exact Nat.mul_pos ih (M_pos b n)
theorem P_growth (b : ℕ→Bool) (n : ℕ) : 2*P b n≤P b (n+1) := by
  rw [P,mul_comm 2]
  rcases M_cases b n with h|h <;> rw [h] <;> omega
def pattern (m j : ℕ) : ℕ :=
  if m=2 then j else if j=0 ∨ j=2 then 0 else if j=4 then 2 else 1
def walk (m a b j : ℕ) : ℕ :=
  if j=0 then 2*a else if j=m then 2*b else
  2*min a b+pattern m (if a≤b then j else m-j)
def digit (m a b j : ℕ) : ℕ :=
  if m=2 then (if a≤b then j else 1-j) else
  if (a≤b ∧ j=3) ∨ (b<a ∧ j=0) then 1 else 0
theorem walk_zero (m a b : ℕ) : walk m a b 0=2*a := by simp [walk]
theorem walk_last {m a b : ℕ} (hm : 0<m) : walk m a b m=2*b := by simp [walk,hm.ne']
theorem walk_loc {m a b j : ℕ} (hm : m=2 ∨ m=4)
    (hab : b=a+1 ∨ a=b+1) (hj : j≤m) :
    2*min a b≤walk m a b j ∧ walk m a b j≤2*min a b+2 := by
  rcases hm with rfl|rfl <;> rcases hab with rfl|rfl <;> interval_cases j <;> simp [walk,pattern,Nat.min_def] <;> omega
theorem walk_step {m a b j : ℕ} (hm : m=2 ∨ m=4)
    (hab : b=a+1 ∨ a=b+1) (hj : j<m) :
    (walk m a b (j+1)=walk m a b j+1 ∨ walk m a b j=walk m a b (j+1)+1) ∧
    min (walk m a b j) (walk m a b (j+1))=2*min a b+digit m a b j := by
  rcases hm with rfl|rfl <;> rcases hab with rfl|rfl <;> interval_cases j <;>
    simp [walk,pattern,digit,Nat.min_def] <;> omega
theorem digit_bound {m a b j : ℕ} (hm : m=2 ∨ m=4) (hj : j<m) : digit m a b j≤1 := by
  rcases hm with rfl|rfl <;> interval_cases j <;> unfold digit <;> split_ifs <;> omega
def node (b : ℕ→Bool) : ℕ→ℕ→ℕ
  | 0,i=>i
  | n+1,i=>walk (M b n) (node b n (i/M b n)) (node b n (i/M b n+1)) (i%M b n)
theorem fixed_node (b : ℕ→Bool) (n i : ℕ) : node b (n+1) (i*M b n)=2*node b n i := by
  rw [node,Nat.mul_div_cancel _ (M_pos b n),Nat.mul_mod_left,walk_zero]
theorem child_node (b : ℕ→Bool) (n i j : ℕ) (hj : j≤M b n) :
    node b (n+1) (i*M b n+j)=walk (M b n) (node b n i) (node b n (i+1)) j := by
  by_cases h : j=M b n
  · subst j
    rw [←Nat.add_one_mul,fixed_node,walk_last (M_pos b n)]
  have hj' : j<M b n := lt_of_le_of_ne hj h
  rw [node,mul_comm i (M b n),Nat.mul_add_div (M_pos b n),Nat.div_eq_of_lt hj',add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj']
theorem adj (b : ℕ→Bool) (n i : ℕ) (hi : i<P b n) :
    node b n (i+1)=node b n i+1 ∨ node b n i=node b n (i+1)+1 := by
  induction n generalizing i with
  | zero=>simp [node]
  | succ n ih=>
    let m:=M b n
    let u:=i/m
    let j:=i%m
    have hm : 0<m := M_pos b n
    have hj : j<m := Nat.mod_lt _ hm
    have E : i=u*m+j := (Nat.div_add_mod' i m).symm
    have hu : u<P b n := by
      change i<P b n*m at hi
      rw [E] at hi
      by_contra! h
      have hh := Nat.mul_le_mul_right m h
      change P b n*m≤u*m at hh
      omega
    have H := walk_step (M_cases b n) (ih u hu) hj
    rw [E,child_node b n u j hj.le,show u*m+j+1=u*m+(j+1) by omega,child_node b n u (j+1) (by omega)]
    exact H.1
theorem node_bounds (b : ℕ→Bool) (n i : ℕ) (hi : i≤P b n) : node b n i≤2^n := by
  induction n generalizing i with
  | zero=>simpa [node,P] using hi
  | succ n ih=>
    let m:=M b n
    let u:=i/m
    let j:=i%m
    have hm : 0<m := M_pos b n
    have hj : j<m := Nat.mod_lt _ hm
    have E : i=u*m+j := (Nat.div_add_mod' i m).symm
    have hu : u≤P b n := by
      change i≤P b n*m at hi
      rw [E] at hi
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_right h hm
      change P b n*m<u*m at hh
      omega
    by_cases h : u=P b n
    · have hJ : j=0 := by change i≤P b n*m at hi; rw [E,h] at hi; omega
      rw [E,hJ,add_zero,fixed_node,pow_succ]
      have H := ih u hu
      omega
    have hU : u<P b n := lt_of_le_of_ne hu h
    have H := walk_loc (M_cases b n) (adj b n u hU) hj.le
    rw [E,child_node b n u j hj.le,pow_succ]
    have h1 := ih u hu
    have h2 := ih (u+1) (by omega)
    rcases adj b n u hU with hA|hA
    · rw [min_eq_left (by omega)] at H
      omega
    · rw [min_eq_right (by omega)] at H
      omega
def lo (b : ℕ→Bool) (n i : ℕ) := min (node b n i) (node b n (i+1))
theorem lo_bound (b : ℕ→Bool) (n i : ℕ) (hi : i<P b n) : lo b n i<2^n := by
  have h1:=node_bounds b n i hi.le
  have h2:=node_bounds b n (i+1) (by omega)
  rcases adj b n i hi with h|h
  · unfold lo; rw [min_eq_left (by omega)]; omega
  · unfold lo; rw [min_eq_right (by omega)]; omega
theorem lo_child (b : ℕ→Bool) (n i j : ℕ) (hi : i<P b n) (hj : j<M b n) :
    lo b (n+1) (i*M b n+j)=2*lo b n i+digit (M b n) (node b n i) (node b n (i+1)) j := by
  unfold lo
  rw [child_node b n i j hj.le,show i*M b n+j+1=i*M b n+(j+1) by omega,child_node b n i (j+1) (by omega)]
  exact (walk_step (M_cases b n) (adj b n i hi) hj).2
end Water
