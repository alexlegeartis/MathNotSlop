import RankCore
open scoped BigOperators
open Matrix
namespace CrossOddtown

noncomputable def embedCard (α : Type*) [Fintype α] (m : ℕ) (h : Fintype.card α ≤ m) : α ↪ Fin m :=
  (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb h)

-- Finite role and label types are explicit.
abbrev Roles (r e : ℕ) := (Fin r ⊕ Fin r) ⊕ Fin e
abbrev Labels (r L e : ℕ) := (Fin r × Fin (L+1)) ⊕ Fin e

def labels {r L e : ℕ} (x y : Fin r → Fin (L+1)) : Roles r e → Labels r L e
  | Sum.inl (Sum.inl h) => Sum.inl (h,x h)
  | Sum.inl (Sum.inr h) => Sum.inl (h,y h)
  | Sum.inr u => Sum.inr u

theorem labels_injective_iff {r L e : ℕ} (x y : Fin r → Fin (L+1)) :
    Function.Injective (labels (e := e) x y) ↔ ∀ h, x h ≠ y h := by
  constructor
  · intro H h he
    have hh := H (a₁ := Sum.inl (Sum.inl h)) (a₂ := Sum.inl (Sum.inr h)) (by simp [labels,he])
    cases hh
  · intro H a b he
    rcases a with (a|a) | a <;> rcases b with (b|b) | b <;> simp [labels] at he ⊢
    all_goals try exact he.1
    all_goals try exact he
    · obtain ⟨rfl,he⟩ := he
      exact False.elim (H a he)
    · obtain ⟨rfl,he⟩ := he
      exact False.elim (H a he.symm)

noncomputable def roleEquiv (k r e : ℕ) (h : k = 2*r+e) : Roles r e ≃ Fin k :=
  Fintype.equivOfCardEq (by simp [Roles]; omega)

noncomputable def labelEmbed (r L e m : ℕ) (h : r*(L+1)+e ≤ m) : Labels r L e ↪ Fin m :=
  embedCard _ m (by simpa [Labels] using h)

def intersectionSize {k m n : ℕ} (A : Fin k → Fin m → Finset (Fin n))
    (i : Fin k → Fin m) : ℕ :=
  (Finset.univ.filter fun z => ∀ h, z ∈ A h (i h)).card

theorem natCast_intersection {k m n : ℕ} (A : Fin k → Fin m → Finset (Fin n))
    (i : Fin k → Fin m) {F : Type*} [Field F] :
    (intersectionSize A i : F) = ∑ z : Fin n, if ∀ h, z ∈ A h (i h) then 1 else 0 := by
  classical
  simp [intersectionSize]

theorem support_pow {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    a^(p-1) = if a ≠ 0 then 1 else 0 := by
  classical
  by_cases h : a = 0
  · have hp : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    simp [h, hp]
  · simp [h, ZMod.pow_card_sub_one_eq_one h]

theorem conjecture2_pools (k r e L m n p : ℕ) [Fact p.Prime]
    (hk : k=2*r+e) (hm : r*(L+1)+e ≤ m)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i : Fin k → Fin m, ((intersectionSize A i : ℕ) : ZMod p) ≠ 0 ↔ Function.Injective i) :
    L^r ≤ n^(p-1) := by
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
    _ ≤ n^(p-1) := by simpa using rank_entryPow_factor U V (p-1)

theorem conjecture2_finite (k m n p : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i : Fin k → Fin m, ((intersectionSize A i : ℕ) : ZMod p) ≠ 0 ↔ Function.Injective i) :
    ((m-k%2)/(k/2)-1)^(k/2) ≤ n^(p-1) := by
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
    exact conjecture2_pools k r e ((m-e)/r-1) m n p he hm A H
  · have hz : (m-e)/r-1=0 := by omega
    simp [← show r = k/2 from rfl, ← show e=k%2 from rfl, hz, hr]

abbrev Ksets (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

def pickSet {k L n : ℕ} (J : Fin k × Fin (L+1) ↪ Fin n)
    (x : Fin k → Fin (L+1)) : Ksets n k :=
  ⟨Finset.univ.image (fun h => J (h,x h)), by
    classical
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact congrArg Prod.fst (J.injective hab)⟩

def complSet {n k : ℕ} (S : Ksets n k) : Ksets n (n-k) :=
  ⟨Finset.univ \ S.1, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [S.2]⟩

theorem pick_subset_compl_iff {k L n : ℕ} (J : Fin k × Fin (L+1) ↪ Fin n)
    (x y : Fin k → Fin (L+1)) :
    (pickSet J x).1 ⊆ (complSet (pickSet J y)).1 ↔ ∀ h, x h ≠ y h := by
  classical
  simp only [pickSet, complSet, Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · intro H h he
    exact H ⟨h,rfl⟩ ⟨h,by rw [he]⟩
  · intro H z hz
    obtain ⟨h,rfl⟩ := hz
    rintro ⟨j,hj⟩
    have h1 := J.injective hj
    have h2 : j=h := congrArg Prod.fst h1
    subst j
    exact H h (congrArg Prod.snd h1).symm

theorem problem1_pools (k L n p : ℕ) [Fact p.Prime] (hn : k*(L+1) ≤ n)
    (M : Matrix (Ksets n k) (Ksets n (n-k)) (ZMod p))
    (H : ∀ K S, M K S ≠ 0 ↔ K.1 ⊆ S.1) :
    L^k ≤ M.rank^(p-1) := by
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
    _ ≤ A.rank^(p-1) := rank_entryPow A (p-1)
    _ ≤ M.rank^(p-1) := Nat.pow_le_pow_left (Matrix.rank_submatrix_le _ _ _) _

theorem problem1_finite (k n p : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (M : Matrix (Ksets n k) (Ksets n (n-k)) (ZMod p))
    (H : ∀ K S, M K S ≠ 0 ↔ K.1 ⊆ S.1) :
    (n/k-1)^k ≤ M.rank^(p-1) := by
  by_cases h : 1 ≤ n/k
  · apply problem1_pools
    · rw [Nat.sub_add_cancel h, Nat.mul_comm]
      exact Nat.div_mul_le_self n k
    · exact H
  · have hz : n/k-1=0 := by omega
    simp [hz,show k≠0 by omega]

end CrossOddtown

