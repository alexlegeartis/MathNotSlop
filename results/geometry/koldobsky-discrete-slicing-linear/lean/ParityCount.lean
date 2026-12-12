import SlicingKernel
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

open Set
namespace KoldobskySplit

theorem parity_level_count {d : ℕ} (K : Set (Fin d → ℝ)) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (v : (Fin d → ℤ) →ₗ[ℤ] ℤ)
    (l r : ℤ)
    (hdepth : ∀ x : Fin d → ℤ, liftZ x ∈ K → v x ∈ Finset.Icc l r)
    [Finite {x : Fin d → ℤ // liftZ x ∈ K ∧ v x = 0}] :
    latticeCount K ≤ (Finset.Icc l r).card * 2^d * sectionCount v K := by
  classical
  let X := {x : Fin d → ℤ // liftZ x ∈ K}
  let Y := {x : Fin d → ℤ // liftZ x ∈ K ∧ v x = 0}
  let Tag := {t : ℤ // t ∈ Finset.Icc l r} × (Fin d → Fin 2)
  let parity (x : Fin d → ℤ) (i : Fin d) : Fin 2 :=
    ⟨(x i % 2).toNat, by omega⟩
  let tag (x : X) : Tag := (⟨v x.val, hdepth x.val x.property⟩, parity x.val)
  let witness (t : Tag) : X → Prop := fun x => tag x = t
  let rep (x : X) : X := Classical.choose (show ∃ y, witness (tag x) y from ⟨x,rfl⟩)
  have hrep (x : X) : tag (rep x) = tag x := Classical.choose_spec (show ∃ y, witness (tag x) y from ⟨x,rfl⟩)
  have hsnd (x : X) (i : Fin d) : (rep x).val i % 2 = x.val i % 2 := by
    have h := congrArg (fun e : Tag => (e.2 i).val) (hrep x)
    change ((rep x).val i % 2).toNat = (x.val i % 2).toNat at h
    omega
  have hf (x : X) : v (rep x).val = v x.val :=
    congrArg (fun t : Tag => t.1.val) (hrep x)
  let half (x : X) : Fin d → ℤ := fun i => (x.val i - (rep x).val i) / 2
  have htwice (x : X) : (2 : ℤ) • half x = x.val - (rep x).val := by
    funext i
    change 2 * ((x.val i - (rep x).val i) / 2) = _
    have h := hsnd x i
    change _ = x.val i - (rep x).val i
    omega
  have hzero (x : X) : v (half x) = 0 := by
    have h := congrArg v (htwice x)
    rw [map_smul, map_sub, hf, sub_self] at h
    change 2 * v (half x) = 0 at h
    omega
  have hK (x : X) : liftZ (half x) ∈ K := by
    have hreal : liftZ (half x) =
        (1/2 : ℝ) • liftZ x.val + (1/2 : ℝ) • (-liftZ (rep x).val) := by
      funext i
      have h := congrFun (htwice x) i
      have h' : (2 : ℝ) * (half x i : ℝ) = (x.val i : ℝ) - ((rep x).val i : ℝ) := by
        exact_mod_cast h
      change ((half x i : ℤ) : ℝ) =
        (1/2 : ℝ) * (x.val i : ℝ) + (1/2 : ℝ) * -(↑((rep x).val i))
      linarith
    rw [hreal]
    exact hconv x.property (hsym _ (rep x).property) (by norm_num) (by norm_num) (by norm_num)
  let f (x : X) : Tag × Y := (tag x, ⟨half x, hK x, hzero x⟩)
  have hfin : Finite Y := inferInstance
  have hc : Nat.card X ≤ Nat.card (Tag × Y) := by
    apply Nat.card_le_card_of_injective f
    intro x y he
    have htag : tag x = tag y := congrArg Prod.fst he
    have hhalf : half x = half y := congrArg (fun t : Tag × Y => t.2.val) he
    have hre : rep x = rep y := by
      unfold rep
      congr
    have a := htwice x
    have b := htwice y
    rw [← hhalf, ← hre] at b
    apply Subtype.ext
    exact sub_left_inj.mp (a.symm.trans b)
  have htagCard : Nat.card Tag = (Finset.Icc l r).card * 2^d := by
    unfold Tag
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card]
    simp
  rw [Nat.card_prod, htagCard] at hc
  exact hc

#print axioms parity_level_count
end KoldobskySplit
