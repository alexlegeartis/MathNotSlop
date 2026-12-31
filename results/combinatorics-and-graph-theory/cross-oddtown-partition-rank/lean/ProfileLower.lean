import Restrictions
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

variable {F : Type*} [Field F]

def partialMono {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} (S : Finset ι)
    (x y : ι → Fin (L+1)) : F :=
    ∏ h, if h ∈ S then delta (x h) (y h) else 1

theorem partialMono_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (S : Finset ι) (x y : ι → Fin (L+1)) :
    (partialMono S x y : F) = if ∀ h ∈ S, x h = y h then 1 else 0 := by
  classical
  by_cases H : ∀ h ∈ S, x h = y h
  · rw [if_pos H]
    apply Finset.prod_eq_one
    intro h hh
    by_cases hS : h ∈ S <;> simp [hS,delta,H]
  · rw [if_neg H]
    push Not at H
    obtain ⟨h,hh,he⟩ := H
    exact Finset.prod_eq_zero (mem_univ h) (by simp [hh,delta,he])

theorem mixedPartial {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (S : Finset ι) (x y : ι → Fin L) :
    (∑ z : ι → Fin (L+1), (partialMono S (fun h => (x h).succ) z : F) *
       ∏ h, diff (y h) (z h)) =
        if S = univ then ∏ h, delta (x h) (y h) else 0 := by
  classical
  change (∑ z : ι → Fin (L+1), (∏ h, if h∈S then delta (x h).succ (z h) else (1:F)) *
       ∏ h, diff (y h) (z h)) = _
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (ι := ι) (κ := fun _ => Fin (L+1))
    (fun h z => (if h∈S then delta (x h).succ z else (1:F)) * diff (y h) z)]
  by_cases hS : S = univ
  · subst S; simp [sum_diff_delta]
  · rw [if_neg hS]
    obtain ⟨h,hh⟩ : ∃ h : ι, h ∉ S := by
      by_contra hn
      push Not at hn
      exact hS (eq_univ_of_forall hn)
    exact Finset.prod_eq_zero (mem_univ h) (by simp [hh,sum_diff])

theorem prod_delta_eq_general {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (x y : ι → Fin L) :
    (∏ h, delta (x h) (y h) : F) = (1 : Matrix (ι → Fin L) (ι → Fin L) F) x y := by
  classical
  by_cases H : x=y
  · subst y; simp [delta]
  · rw [Matrix.one_apply_ne H]
    obtain ⟨h,hh⟩ : ∃ h, x h ≠ y h := by
      by_contra hn
      push Not at hn
      exact H (funext hn)
    exact Finset.prod_eq_zero (mem_univ h) (by simp [delta,hh])

def RowRole {k : ℕ} (P : Part k) (a : Fin k) : Prop :=
  ∃ h : NB P, a = rep h

theorem rowRole_iff {k : ℕ} (P : Part k) (a : Fin k) :
    RowRole P a ↔ ∃ h : NB P, P.part a = h.1 ∧ a = rep h := by
  constructor
  · rintro ⟨h,rfl⟩; exact ⟨h,part_rep h,rfl⟩
  · rintro ⟨h,_,ha⟩; exact ⟨h,ha⟩

theorem row_pool_same {k L m : ℕ} (P : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (x y y' : NB P → Fin (L+1)) (a : Fin k) (ha : RowRole P a) :
    poolTuple P J x y a = poolTuple P J x y' a := by
  classical
  obtain ⟨h,hP,hr⟩ := (rowRole_iff P a).mp ha
  apply congrArg J
  apply Prod.ext
  · rfl
  · rw [blockLabel_snd_large x y h a hP, blockLabel_snd_large x y' h a hP]
    simp [hr]

theorem col_pool_same {k L m : ℕ} (P : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (x x' y : NB P → Fin (L+1)) (a : Fin k) (ha : ¬RowRole P a) :
    poolTuple P J x y a = poolTuple P J x' y a := by
  classical
  apply congrArg J
  apply Prod.ext
  · rfl
  · by_cases h : 2 ≤ (P.part a).card
    · let B : NB P := ⟨P.part a,mem_filter.mpr ⟨P.part_mem.mpr (mem_univ a),h⟩⟩
      rw [blockLabel_snd_large x y B a rfl, blockLabel_snd_large x' y B a rfl]
      have hne : a ≠ rep B := fun he => ha ⟨B,he⟩
      simp [hne]
    · simp [blockLabel,h]

noncomputable def profileMatrix {k L m : ℕ} (P : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (f : Part k → F) : Matrix (NB P → Fin (L+1)) (NB P → Fin (L+1)) F :=
  fun x y => f (equalityPart (poolTuple P J x y))

theorem profileMatrix_upper {k L m n p : ℕ} [Fact p.Prime] (P : Part k)
    (J : PB P × Fin (L+1) ↪ Fin m) (f : Part k → ZMod p)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i)) :
    (profileMatrix P J f).rank ≤ n := by
  classical
  let U : Matrix (NB P → Fin (L+1)) (Fin n) (ZMod p) :=
    fun x z => if ∀ a, RowRole P a → z ∈ A a (poolTuple P J x (fun _ => 0) a) then 1 else 0
  let V : Matrix (Fin n) (NB P → Fin (L+1)) (ZMod p) :=
    fun z y => if ∀ a, ¬RowRole P a → z ∈ A a (poolTuple P J (fun _ => 0) y a) then 1 else 0
  have he : profileMatrix P J f = U*V := by
    ext x y
    change f (equalityPart (poolTuple P J x y)) = ∑ z, U x z * V z y
    rw [← H, natCast_intersection]
    apply Finset.sum_congr rfl
    intro z hz
    have hh : (∀ a, z ∈ A a (poolTuple P J x y a)) ↔
      (∀ a, RowRole P a → z ∈ A a (poolTuple P J x (fun _ => 0) a)) ∧
      (∀ a, ¬RowRole P a → z ∈ A a (poolTuple P J (fun _ => 0) y a)) := by
      constructor
      · intro H'
        exact ⟨fun a ha => row_pool_same P J x y _ a ha ▸ H' a,
          fun a ha => col_pool_same P J x _ y a ha ▸ H' a⟩
      · rintro ⟨HL,HR⟩ a
        by_cases ha : RowRole P a
        · rw [row_pool_same P J x y _ a ha]; exact HL a ha
        · rw [col_pool_same P J x _ y a ha]; exact HR a ha
    simp only [hh,U,V]
    split_ifs <;> simp_all
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width U)

noncomputable def coeffTerm {k L : ℕ} (P Q : Part k) (c : Part k → F) (x y : NB P → Fin (L+1)) : F := by
  classical
  exact if Q≤P then c Q * partialMono (refIndex P Q) x y else 0

theorem profileMatrix_expansion {k L m : ℕ} (P : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (f c : Part k → F) (H : ZetaExpansion f c) (x y : NB P → Fin (L+1)) :
    profileMatrix P J f x y =
      ∑ Q : Part k, coeffTerm P Q c x y := by
  classical
  change f (equalityPart (poolTuple P J x y)) = _
  rw [H, lowerSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Q hQ
  simp only [coeffTerm, pool_le_iff, partialMono_ite]
  split_ifs <;> simp_all

theorem profileMatrix_lower {k L m : ℕ} (P : Part k) (J : PB P × Fin (L+1) ↪ Fin m)
    (f c : Part k → F) (H : ZetaExpansion f c) (hP : c P ≠ 0)
    (hmax : ∀ Q, c Q ≠ 0 → bcount Q ≤ bcount P)
    (hmin : ∀ Q, c Q ≠ 0 → bcount Q = bcount P → nRoles P ≤ nRoles Q) :
    L^(bcount P) ≤ (profileMatrix P J f).rank := by
  classical
  let B := (profileMatrix P J f).submatrix (fun x : NB P → Fin L => fun h => (x h).succ) id
  let D : Matrix (NB P → Fin (L+1)) (NB P → Fin L) F := fun z y => ∏ h, diff (y h) (z h)
  have he : B*D = c P • (1 : Matrix (NB P → Fin L) (NB P → Fin L) F) := by
    ext x y
    change (∑ z : NB P → Fin (L+1), profileMatrix P J f (fun h => (x h).succ) z *
      ∏ h, diff (y h) (z h)) = c P * (1 : Matrix (NB P → Fin L) (NB P → Fin L) F) x y
    simp only [profileMatrix_expansion P J f c H, coeffTerm, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (Q : Part k) :
        (∑ z : NB P → Fin (L+1), (if Q≤P then c Q * partialMono (refIndex P Q) (fun h => (x h).succ) z else 0) *
          ∏ h, diff (y h) (z h)) =
          if Q=P then c P * (∏ h, delta (x h) (y h)) else 0 := by
      by_cases hQP : Q≤P
      · simp only [if_pos hQP, mul_assoc, ← Finset.mul_sum, mixedPartial]
        by_cases hQ : Q=P
        · subst Q
          have hr : refIndex P P = univ := by
            ext h
            simp [mem_refIndex, part_rep, nb_large h]
          simp [hr]
        · rw [if_neg hQ]
          by_cases hcf : c Q = 0
          · simp [hcf]
          · have hn : refIndex P Q ≠ univ := fun hf => hQ (refIndex_top_unique P Q hQP hf
              (hmax Q hcf) (hmin Q hcf))
            rw [if_neg hn, mul_zero]
      · have hne : Q ≠ P := fun e => hQP (e ▸ le_rfl)
        simp [hQP,hne]
    simp only [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, prod_delta_eq_general]
  have hs : c P ∈ nonZeroDivisors F := mem_nonZeroDivisors_of_ne_zero hP
  calc
    L^(bcount P) = (B*D).rank := by
      rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ hs, Matrix.rank_one, Fintype.card_fun, Fintype.card_fin, nb_card]
    _ ≤ B.rank := Matrix.rank_mul_le_left _ _
    _ ≤ (profileMatrix P J f).rank := Matrix.rank_submatrix_le _ _ _

theorem partition_profile_lower_pools {k L m n p : ℕ} [Fact p.Prime]
    (P : Part k) (hm : P.parts.card*(L+1) ≤ m)
    (f : Part k → ZMod p) (hP : coeff f P ≠ 0)
    (hmax : ∀ Q, coeff f Q ≠ 0 → bcount Q ≤ bcount P)
    (hmin : ∀ Q, coeff f Q ≠ 0 → bcount Q = bcount P → nRoles P ≤ nRoles Q)
    (A : Fin k → Fin m → Finset (Fin n))
    (H : ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i)) :
    L^(bcount P) ≤ n := by
  let J := embedCard (PB P × Fin (L+1)) m (by simp [hm])
  exact (profileMatrix_lower P J f (coeff f) (coeff_expansion f) hP hmax hmin).trans
    (profileMatrix_upper P J f A H)

end CrossOddtown

