import Core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sigma.Basic
namespace Blockwise
open Finset
abbrev Supp (k d : ℕ) := ↥((univ : Finset (Fin k)).powersetCard d)
variable {n k d j : ℕ}
lemma supp_card (U : Supp k d) : U.val.card = d := (mem_powersetCard.mp U.property).2
def famShape (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n) (U : Supp k d) : Shape n where
  k := k
  hk := hk
  len := fun i => if i ∈ U.val then j else 1
  allowed := by intro i; split <;> simp_all
  total := by
    have h (i : Fin k) : (if i ∈ U.val then j else 1) =
        1 + (if i ∈ U.val then j-1 else 0) := by split <;> omega
    simp_rw [h]
    rw [sum_add_distrib,sum_ite_mem_eq U.val (fun _ => j-1),sum_const,sum_const,supp_card]
    simpa using hn
abbrev Family (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n) :=
  (U : Supp k d) × (famShape hk hj hn U).Data
def famRoot (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n)
    (x : Family hk hj hn) : Root n := ⟨famShape hk hj hn x.1,x.2⟩
lemma famShape_inj (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n) :
    Function.Injective (famShape hk hj hn) := by
  intro U W h
  have he : (fun i : Fin k => if i ∈ U.val then j else 1) =
      (fun i : Fin k => if i ∈ W.val then j else 1) := by
    unfold famShape at h
    cases Shape.mk.inj h with
    | intro _ H => exact eq_of_heq H
  apply Subtype.ext
  ext i
  have hi := congrFun he i
  by_cases u : i ∈ U.val <;> by_cases w : i ∈ W.val <;>
    simp [u,w] at hi ⊢ <;> omega
lemma famRoot_inj (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n) :
    Function.Injective (famRoot hk hj hn) := by
  rintro ⟨U,x⟩ ⟨W,y⟩ e
  have m := Sigma.mk.inj e
  have hu : U = W := famShape_inj hk hj hn m.1
  subst W
  have hxy : x = y := eq_of_heq m.2
  subst y; rfl
lemma family_card (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n) :
    Fintype.card (Family hk hj hn) = k.choose d * (sc k * wc j ^ d) := by
  have h (U : Supp k d) : Fintype.card (famShape hk hj hn U).Data = sc k * wc j ^ d := by
    unfold Shape.Data
    rw [Fintype.card_prod,Fintype.card_pi]
    have c (i : Fin k) : Fintype.card (BWPerm ((famShape hk hj hn U).len i)) =
        if i ∈ U.val then wc j else 1 := by
      change wc (if i ∈ U.val then j else 1) = _
      split <;> simp [wc_one]
    change sc k * (∏ i : Fin k, Fintype.card (BWPerm ((famShape hk hj hn U).len i))) = _
    simp_rw [c]
    rw [prod_ite_mem_eq U.val (fun _ => wc j),prod_const,supp_card]
  unfold Family
  rw [Fintype.card_sigma]
  simp_rw [h]
  rw [sum_const,card_univ]
  simp [Supp,card_powersetCard]
lemma famRoot_iff (hk : 4 ≤ k) (hj : 4 ≤ j) (hn : k+d*(j-1)=n) (r : Root n) :
    r ∈ Set.range (famRoot hk hj hn) ↔
    r.1.k=k ∧ ∃ U : Finset (Fin r.1.k), U.card=d ∧
      ∀ i, r.1.len i = if i ∈ U then j else 1 := by
  constructor
  · rintro ⟨⟨U,x⟩,rfl⟩
    exact ⟨rfl,U.val,supp_card U,fun _ => rfl⟩
  rcases r with ⟨⟨l,hl,f,ha,ht⟩,x⟩
  rintro ⟨e,U,hU,hf⟩
  change l=k at e
  subst l
  change Finset (Fin k) at U
  change U.card=d at hU
  change ∀ i, f i = if i ∈ U then j else 1 at hf
  have ef := funext hf
  subst f
  let W : Supp k d := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hU⟩⟩
  exact ⟨⟨W,x⟩,rfl⟩
end Blockwise
