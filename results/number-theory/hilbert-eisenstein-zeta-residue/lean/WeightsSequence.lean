import Exception

namespace EisensteinCongruence

open Filter

variable {F G : Type*} [Field F]

def weightSeq (p j : ℕ) := (p-1)*p^j

theorem val_pow_p (V : Valuation F) {p : ℕ}
    (vp : V.val (p:F)=(1:WithTop ℤ)) (j : ℕ) :
    V.val ((p:F)^j) = ((j:ℤ):WithTop ℤ) := by
  induction j with
  | zero => simp [V.one]
  | succ j ih =>
    rw [pow_succ,V.mul,ih,vp,Int.natCast_succ,WithTop.coe_add,WithTop.coe_one]

theorem weightSeq_small (V : Valuation F) {p : ℕ}
    (vp : V.val (p:F)=(1:WithTop ℤ)) (vi : 0 ≤ V.val ((p-1:ℕ):F)) (B : ℤ) :
    ∀ᶠ j in atTop, (B:WithTop ℤ) ≤ V.val ((weightSeq p j:ℕ):F) := by
  filter_upwards [eventually_ge_atTop B.toNat] with j hj
  have H : B ≤ (j:ℤ) := by omega
  rw [weightSeq,Nat.cast_mul,Nat.cast_pow,V.mul,val_pow_p V vp,add_comm]
  exact (WithTop.coe_le_coe.mpr H).trans (le_add_of_nonneg_right vi)

theorem weightSeq_even_pos {p : ℕ} (p1 : 1 < p) (e : Even (p-1)) (j : ℕ) :
    0 < weightSeq p j ∧ Even (weightSeq p j) := by
  unfold weightSeq
  exact ⟨Nat.mul_pos (by omega) (pow_pos (by omega : 0 < p) _),e.mul_right _⟩

theorem weightSeq_norm_difference (V : Valuation F) {p D k : ℕ} (b kVal : ℤ)
    (vp : V.val (p:F)=(1:WithTop ℤ)) (vi : 0 ≤ V.val ((p-1:ℕ):F))
    (vk : V.val (k:F) = (kVal:WithTop ℤ))
    {N : G → F}
    (Dmul : D ∣ p-1) (Dk : D ∣ k)
    (wildLTE : ∀ l, D ∣ l → ((kVal:ℤ):WithTop ℤ) ≤ V.val ((k:F)-(l:F)) →
      ∀ x, ((b+kVal:ℤ):WithTop ℤ) ≤ V.val (N x^(k-1)-N x^(l-1))) :
    ∀ᶠ j in atTop, ∀ x, ((b+kVal:ℤ):WithTop ℤ) ≤
      V.val (N x^(k-1)-N x^(weightSeq p j-1)) := by
  filter_upwards [weightSeq_small V vp vi kVal] with j hj
  have hd : D ∣ weightSeq p j := Dmul.trans (dvd_mul_right _ _)
  have Hv := sub_bound V (k:F) (weightSeq p j:F)
  rw [vk] at Hv
  exact wildLTE _ hd ((le_min le_rfl hj).trans Hv)

#print axioms weightSeq_norm_difference
end EisensteinCongruence
