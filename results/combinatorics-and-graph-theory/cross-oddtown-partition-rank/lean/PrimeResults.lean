import SharpRank
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

theorem conjecture2_pools_sharp (k r e L m n p : ℕ) [Fact p.Prime]
    (hk : k=2*r+e) (hm : r*(L+1)+e ≤ m)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i : Fin k → Fin m, ((intersectionSize A i : ℕ) : ZMod p) ≠ 0 ↔ Function.Injective i) :
    L^r ≤ ∑ j ∈ Finset.Icc 1 (p-1), n.choose j := by
  classical
  let E := roleEquiv k r e hk
  let J := labelEmbed r L e m hm
  let i (x y : Fin r → Fin (L+1)) : Fin k → Fin m :=
    J ∘ labels (e := e) x y ∘ E.symm
  let U : Matrix (Fin r → Fin (L+1)) (Fin n) (ZMod p) :=
    fun x z => if (∀ h : Fin r, z ∈ A (E (Sum.inl (Sum.inl h))) (J (Sum.inl (h,x h)))) ∧
                  (∀ u : Fin e, z ∈ A (E (Sum.inr u)) (J (Sum.inr u))) then 1 else 0
  let V : Matrix (Fin n) (Fin r → Fin (L+1)) (ZMod p) :=
    fun z y => if ∀ h : Fin r, z ∈ A (E (Sum.inl (Sum.inr h))) (J (Sum.inl (h,y h))) then 1 else 0
  have he (x y : Fin r → Fin (L+1)) : (U*V) x y = (intersectionSize A (i x y) : ZMod p) := by
    rw [natCast_intersection]
    change (∑ z, U x z * V z y) = _
    apply Finset.sum_congr rfl
    intro z hz
    have hsplit : (∀ h, z ∈ A h (i x y h)) ↔
      ((∀ h : Fin r, z ∈ A (E (Sum.inl (Sum.inl h))) (J (Sum.inl (h,x h)))) ∧
        (∀ u : Fin e, z ∈ A (E (Sum.inr u)) (J (Sum.inr u)))) ∧
       (∀ h : Fin r, z ∈ A (E (Sum.inl (Sum.inr h))) (J (Sum.inl (h,y h)))) := by
      rw [← E.forall_congr_right (q := fun h => z ∈ A h (i x y h))]
      simp only [i, Function.comp_apply, Equiv.symm_apply_apply, Sum.forall, labels]
      tauto
    simp only [hsplit, U, V]
    split_ifs <;> simp_all
  have hinj (x y : Fin r → Fin (L+1)) : Function.Injective (i x y) ↔ ∀ h, x h ≠ y h := by
    rw [← labels_injective_iff (e := e)]
    constructor
    · intro hi a b hab
      have hh := hi (a₁ := E a) (a₂ := E b) (by simp [i,hab])
      exact E.injective hh
    · intro hh a b hab
      exact E.symm.injective (hh (J.injective hab))
  have hs : entryPow (U*V) (p-1) = neqMatrix r L := by
    ext x y
    change ((U*V) x y)^(p-1) = _
    rw [he, support_pow, neqMatrix_apply]
    simp only [H, hinj]
  calc
    L^r ≤ (neqMatrix r L : Matrix _ _ (ZMod p)).rank := neq_rank_lower r L
    _ = (entryPow (U*V) (p-1)).rank := by rw [hs]
    _ ≤ ∑ j ∈ Finset.Icc 1 (p-1), n.choose j := by
      have hU (i j) : U i j=0 ∨ U i j=1 := by unfold U; split_ifs <;> simp
      have hp : 0<p-1 := by have := (Fact.out : p.Prime).two_le; omega
      simpa using rank_pow_boolean_factor U V hU (p-1) hp

theorem conjecture2_finite_sharp (k m n p : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i : Fin k → Fin m, ((intersectionSize A i : ℕ) : ZMod p) ≠ 0 ↔ Function.Injective i) :
    ((m-k%2)/(k/2)-1)^(k/2) ≤ ∑ j ∈ Finset.Icc 1 (p-1), n.choose j := by
  let r := k/2
  let e := k%2
  have hr : r ≠ 0 := by dsimp [r]; omega
  have he : k = 2*r+e := by dsimp [r,e]; omega
  by_cases h : 1 ≤ (m-e)/r
  · have hm : r*(((m-e)/r-1)+1)+e ≤ m := by
      rw [Nat.sub_add_cancel h, Nat.mul_comm]
      have h1 := Nat.div_mul_le_self (m-e) r
      have hh : e ≤ m := by
        by_contra hn
        have h0 : m-e=0 := by omega
        rw [h0, Nat.zero_div] at h
        omega
      omega
    exact conjecture2_pools_sharp k r e ((m-e)/r-1) m n p he hm A H
  · have hz : (m-e)/r-1=0 := by omega
    simp [← show r = k/2 from rfl, ← show e=k%2 from rfl, hz, hr]

theorem problem1_pools_sharp (k L n p : ℕ) [Fact p.Prime] (hn : k*(L+1) ≤ n)
    (M : Matrix (Ksets n k) (Ksets n (n-k)) (ZMod p))
    (H : ∀ K S, M K S ≠ 0 ↔ K.1 ⊆ S.1) :
    L^k ≤ (M.rank+p-2).choose (p-1) := by
  classical
  let J := embedCard (Fin k × Fin (L+1)) n (by simpa using hn)
  let A := M.submatrix (pickSet J) (fun y => complSet (pickSet J y))
  have hs : entryPow A (p-1) = neqMatrix k L := by
    ext x y
    change (M (pickSet J x) (complSet (pickSet J y)))^(p-1) = _
    rw [support_pow, neqMatrix_apply]
    simp only [H, pick_subset_compl_iff]
  calc
    L^k ≤ (neqMatrix k L : Matrix _ _ (ZMod p)).rank := neq_rank_lower k L
    _ = (entryPow A (p-1)).rank := by rw [hs]
    _ ≤ (A.rank+(p-1)-1).choose (p-1) := rank_pow_binomial A (p-1)
    _ ≤ (M.rank+p-2).choose (p-1) := by
      apply Nat.choose_le_choose
      have hr := Matrix.rank_submatrix_le M (pickSet J) (fun y => complSet (pickSet J y))
      change A.rank ≤ M.rank at hr
      have hp := (Fact.out : p.Prime).two_le
      omega

theorem problem1_finite_sharp (k n p : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (M : Matrix (Ksets n k) (Ksets n (n-k)) (ZMod p))
    (H : ∀ K S, M K S ≠ 0 ↔ K.1 ⊆ S.1) :
    (n/k-1)^k ≤ (M.rank+p-2).choose (p-1) := by
  by_cases h : 1 ≤ n/k
  · apply problem1_pools_sharp
    · rw [Nat.sub_add_cancel h, Nat.mul_comm]
      exact Nat.div_mul_le_self n k
    · exact H
  · have hz : n/k-1=0 := by omega
    simp [hz,show k≠0 by omega]

theorem m_div_bound (m r e : ℕ) (hr : 0<r) :
    m ≤ (3*r+e) * max 1 ((m-e)/r-1) := by
  let L := max 1 ((m-e)/r-1)
  have hL : 1≤L := le_max_left _ _
  have hq : (m-e)/r + 1 ≤ 3*L := by
    have := le_max_right 1 ((m-e)/r-1)
    change (m-e)/r-1 ≤ L at this
    omega
  have hmod := Nat.mod_lt (m-e) hr
  have hdiv := Nat.mod_add_div (m-e) r
  have h1 : m≤r*((m-e)/r+1)+e := by rw [Nat.mul_add,Nat.mul_one]; omega
  have h2 := Nat.mul_le_mul_left r hq
  have h3 : e≤e*L := by
    simpa using Nat.mul_le_mul_left e hL
  calc
    m ≤ r*((m-e)/r+1)+e := h1
    _ ≤ r*(3*L)+e*L := Nat.add_le_add h2 h3
    _ = _ := by change _ = (3*r+e)*L; ring

theorem conjecture2_original_power (k m n p : ℕ) [Fact p.Prime] (hk : 2≤k)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i : Fin k → Fin m, ((intersectionSize A i : ℕ) : ZMod p) ≠ 0 ↔ Function.Injective i) :
    m^(k/2) ≤ (3*(k/2)+k%2)^(k/2) * (max 1 n)^(p-1) := by
  let r := k/2
  let e := k%2
  let L := (m-e)/r-1
  have hr : 0<r := by dsimp [r]; omega
  have hL : L^r ≤ n^(p-1) := conjecture2_finite k m n p hk A H
  have hmax : (max 1 L)^r ≤ (max 1 n)^(p-1) := by
    by_cases h : L≤1
    · rw [max_eq_left h,one_pow]
      exact Nat.one_le_pow _ _ (by have := le_max_left 1 n; omega)
    · rw [max_eq_right (by omega : 1≤L)]
      exact hL.trans (Nat.pow_le_pow_left (le_max_right _ _) _)
  have hm := Nat.pow_le_pow_left (m_div_bound m r e hr) r
  rw [Nat.mul_pow] at hm
  exact hm.trans (Nat.mul_le_mul_left _ hmax)

theorem problem1_original_power (k n p : ℕ) [Fact p.Prime] (hk : 2≤k) (hn : 2*k≤n)
    (M : Matrix (Ksets n k) (Ksets n (n-k)) (ZMod p))
    (H : ∀ K S, M K S ≠ 0 ↔ K.1 ⊆ S.1) :
    n^k ≤ (3*k)^k * M.rank^(p-1) := by
  have hh := Nat.pow_le_pow_left (div_floor_bound n k (by omega) hn) k
  rw [Nat.mul_pow] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (problem1_finite k n p hk M H))

theorem threshold_degree_constant (k t : ℕ) (hk : 2≤k) (H : t≤1 ∨ k<t) :
    degree (thresholdProfile k t)=0 := by
  apply (degree_zero_iff_constant _).mpr
  rcases H with h|h
  · refine ⟨0,fun P => ?_⟩
    have hp : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    have hpos : 0<P.parts.card := card_pos.mpr (P.parts_nonempty hp.ne_empty)
    exact if_neg (by omega)
  · refine ⟨1,fun P => ?_⟩
    have hp : P.parts.card≤k := by simpa using P.card_parts_le_card
    exact if_pos (by omega)

theorem profile_family_power_bound {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p)
    (hk : 2≤k) (hd : 0<degree f) {m n : ℕ} (H : Realizes f m n) :
    m^(degree f) ≤ (3*k)^(degree f) * max 1 n := by
  by_cases hm : 2*k≤m
  · have hh := Nat.pow_le_pow_left (div_floor_bound m k (by omega) hm) (degree f)
    rw [Nat.mul_pow] at hh
    exact hh.trans (Nat.mul_le_mul_left _ ((finite_profile_lower f hk hd H).trans (le_max_right _ _)))
  · have hh := Nat.pow_le_pow_left (show m≤3*k by omega) (degree f)
    exact hh.trans (by simpa using Nat.mul_le_mul_left ((3*k)^(degree f)) (le_max_left 1 n))

end CrossOddtown

