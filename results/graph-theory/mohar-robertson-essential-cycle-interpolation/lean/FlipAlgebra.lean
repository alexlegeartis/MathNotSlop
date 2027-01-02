import Model
import Rank
namespace Interp
noncomputable section
variable {X D : Type*} [AddCommGroup X] [Module K X]
lemma wedge_self (u : X→ₗ[K] K) : wedge u u=0 := by
  ext x y
  simp only [wedge_apply,LinearMap.zero_apply]
  exact CharTwo.add_self_eq_zero _
lemma wedge_smul_left (u v : X→ₗ[K] K) (c : K) :
    wedge (c • u) v=c • wedge u v := by
  ext x y; simp; ring
lemma wedge_smul_right (u v : X→ₗ[K] K) (c : K) :
    wedge u (c • v)=c • wedge u v := by
  rw [wedge_comm u,wedge_smul_left,wedge_comm v]
lemma wedge_add_left (u v w : X→ₗ[K] K) :
    wedge (u+v) w=wedge u w+wedge v w := by
  rw [wedge_comm (u+v),wedge_add,wedge_comm w u,wedge_comm w v]
lemma wedge_sum_left {I : Type*} (s : Finset I) (f : I→X→ₗ[K] K) (w : X→ₗ[K] K) :
    wedge (∑ i∈s,f i) w=∑ i∈s,wedge (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x y; simp
  | @insert a s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,wedge_add_left,ih]
lemma tot_const (e : D → X→ₗ[K] K) (L : List D) (w : X→ₗ[K] K)
    (h : ∀ d ∈ L,e d=w) : tot e L=(L.length:K) • w := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [tot_cons,h a (by simp),ih (fun d hd=>h d (by simp [hd])),List.length_cons,Nat.cast_succ,add_smul,one_smul,add_comm]
lemma block_exchange (e : D→X→ₗ[K] K) (P L M Q : List D) (a : D) :
    localQ e (P++M++[a]++L++Q)=
      localQ e (P++L++[a]++M++Q)+wedge (e a) (tot e L)+wedge (e a) (tot e M)+wedge (tot e L) (tot e M) := by
  simp only [local_append]
  ext x y
  simp only [LinearMap.add_apply,outer_apply,wedge_apply,tot_append,tot_cons,tot_nil,add_zero,local_cons,local_nil,LinearMap.zero_apply,mul_zero,zero_add]
  ring_nf
  simp only [show (2:K)=0 from CharTwo.two_eq_zero,mul_zero,zero_add,add_zero]
lemma block_exchange_same (e : D→X→ₗ[K] K) (P L M Q : List D) (a : D)
    (w : X→ₗ[K] K) (hL : ∀ d∈L,e d=w) (hM : ∀ d∈M,e d=w) :
    localQ e (P++M++[a]++L++Q)=localQ e (P++L++[a]++M++Q)+
      wedge (((L.length+M.length:ℕ):K) • e a) w := by
  rw [block_exchange,tot_const e L w hL,tot_const e M w hM]
  rw [wedge_smul_right,wedge_smul_right,wedge_smul_left,wedge_smul_right,wedge_self,smul_zero,smul_zero,add_zero,
    wedge_smul_left,Nat.cast_add,add_smul]
  abel

end
end Interp
