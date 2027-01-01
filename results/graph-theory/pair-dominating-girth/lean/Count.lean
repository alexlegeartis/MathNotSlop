import Weight
import Binomial
open scoped BigOperators
namespace PDG
open Finset

lemma per_level_bound {k h j:ℕ} (hk:2≤k) (hj:j<h):
    (M k h).choose (k^j)≤k^((h-j+3)*k^j):=by
  let B:=2*k^(h-j)
  have hB:0<B:=by dsimp [B];positivity
  have H:M k h≤B*k^j:=by
    calc
      _≤2*k^h:=M_bound hk
      _=B*k^j:=by dsimp [B];rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hj.le]
  have C:=choose_bound (M k h) (k^j) B hB H
  have hb:4*B≤k^(h-j+3):=by
    dsimp [B]
    rw [←Nat.mul_assoc,pow_add]
    calc
      4*2*k^(h-j)≤k^3*k^(h-j):=Nat.mul_le_mul_right _ (by
        have J:2^3≤k^3:=Nat.pow_le_pow_left hk _
        exact J)
      _=_:=Nat.mul_comm ..
  calc
    _≤(4*B)^(k^j):=C
    _≤(k^(h-j+3))^(k^j):=Nat.pow_le_pow_left hb _
    _=k^((h-j+3)*k^j):=(pow_mul ..).symm

theorem N_bound {k h:ℕ} (hk:2≤k):N k h≤k^(5*k^h):=by
  unfold N
  calc
    _≤∏j∈range h,k^((h-j+3)*k^j):=Finset.prod_le_prod' (fun j hj=>per_level_bound hk (Finset.mem_range.mp hj))
    _=k^(∑j∈range h,(h-j+3)*k^j):=Finset.prod_pow_eq_pow_sum ..
    _≤k^(5*k^h):=Nat.pow_le_pow_right (by omega) (weighted_bound hk)

/-- The order bound that simultaneously yields the binary constant and a
uniform extension to every k≥2. -/
theorem N_double_exp {k h:ℕ} (hk:2≤k):N k h≤2^(k^(h+3)):=by
  apply (N_bound hk).trans
  by_cases E:k=2
  · subst k
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_add]
    norm_num
    omega
  · have K:3≤k:=by omega
    have Hk:k≤2^k:=Nat.lt_two_pow_self.le
    calc
      k^(5*k^h)≤(2^k)^(5*k^h):=Nat.pow_le_pow_left Hk _
      _=2^(k*(5*k^h)):=(pow_mul ..).symm
      _≤2^(k^(h+3)):=by
        apply Nat.pow_le_pow_right (by decide)
        have H5:5≤k^2:=le_trans (by decide : 5≤3^2) (Nat.pow_le_pow_left K 2)
        calc
          k*(5*k^h)=k^h*(k*5):=by ac_rfl
          _≤k^h*(k*k^2):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ H5)
          _=k^(h+3):=by rw [←pow_succ',←pow_add]

end PDG
