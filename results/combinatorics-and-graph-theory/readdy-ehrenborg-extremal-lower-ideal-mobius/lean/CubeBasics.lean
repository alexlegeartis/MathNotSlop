import Mathlib.Data.Fintype.Option
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.PiLex
import Mathlib.Order.Cover
import Mathlib.Tactic

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy

inductive Symbol (r : ℕ)
  | color (c : Fin r)
  | star
  deriving DecidableEq, Fintype

instance {r : ℕ} : LE (Symbol r) := ⟨fun a b=>a=b ∨ b=Symbol.star⟩
instance {r : ℕ} : PartialOrder (Symbol r) where
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    change x=y ∨ y=Symbol.star at hxy
    change y=z ∨ z=Symbol.star at hyz
    change x=z ∨ z=Symbol.star
    rcases hyz with rfl|h
    · exact hxy
    · exact Or.inr h
  le_antisymm x y hxy hyx := by
    change x=y ∨ y=Symbol.star at hxy
    change y=x ∨ x=Symbol.star at hyx
    rcases hxy with h|hy
    · exact h
    · rcases hyx with h|hx
      · exact h.symm
      · exact hx.trans hy.symm
instance {r : ℕ} : OrderTop (Symbol r) where
  top := Symbol.star
  le_top x := Or.inr rfl
instance {r : ℕ} : DecidableLE (Symbol r) := fun a b => inferInstanceAs (Decidable (a=b ∨ b=Symbol.star))

@[simp] lemma symbol_top (r : ℕ) : (⊤ : Symbol r)=Symbol.star := rfl
lemma symbol_le_iff {r : ℕ} {a b : Symbol r} : a≤b ↔ a=b ∨ b=Symbol.star := Iff.rfl
lemma star_le_iff {r : ℕ} {a : Symbol r} : Symbol.star≤a ↔ a=Symbol.star := by
  rw [symbol_le_iff]; exact ⟨fun h=>h.elim Eq.symm id,Or.inr⟩

abbrev String (r n : ℕ) := Fin n→Symbol r
abbrev Cube (r n : ℕ) := WithBot (String r n)
instance (r n : ℕ) : Fintype (Cube r n) := inferInstanceAs (Fintype (Option (String r n)))
def stars {r n : ℕ} (f : String r n) : Finset (Fin n) := Finset.univ.filter (fun i=>f i=Symbol.star)
def starCount {r n : ℕ} (f : String r n) : ℕ := (stars f).card
@[simp] lemma mem_stars {r n : ℕ} (f : String r n) (i : Fin n) : i∈stars f ↔ f i=Symbol.star := by simp [stars]
lemma starCount_le {r n : ℕ} (f : String r n) : starCount f≤n := by
  unfold starCount; exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n)
lemma stars_mono {r n : ℕ} {f g : String r n} (h : f≤g) : stars f⊆stars g := by
  intro i hi
  have hf := (mem_stars f i).mp hi
  exact (mem_stars g i).mpr (star_le_iff.mp (hf ▸ h i))
lemma stars_strict {r n : ℕ} {f g : String r n} (h : f<g) : stars f ⊂ stars g := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨stars_mono h.le,?_⟩
  intro he
  have hf : f=g := by
    funext i
    rcases symbol_le_iff.mp (h.le i) with hfg|hg
    · exact hfg
    · have hmem : i∈stars g := (mem_stars g i).mpr hg
      rw [←he] at hmem
      exact ((mem_stars f i).mp hmem).trans hg.symm
  exact h.ne hf
lemma starCount_strict {r n : ℕ} : StrictMono (starCount (r:=r) (n:=n)) :=
  fun _ _ h=>Finset.card_lt_card (stars_strict h)

-- The actual r-cubical lattice: coordinatewise ordering, with a new bottom.
def cubeRank {r n : ℕ} : Cube r n→ℕ
  | none => 0
  | some f => starCount f+1

@[simp] lemma cubeRank_bot (r n : ℕ) : cubeRank (⊥ : Cube r n)=0 := rfl
@[simp] lemma cubeRank_coe {r n : ℕ} (f : String r n) : cubeRank (f:Cube r n)=starCount f+1 := rfl
@[simp] lemma starCount_top (r n : ℕ) : starCount (⊤ : String r n)=n := by simp [starCount,stars,Pi.top_apply]
@[simp] lemma cubeRank_top (r n : ℕ) : cubeRank (⊤ : Cube r n)=n+1 := by
  change starCount (⊤ : String r n)+1=n+1; rw [starCount_top]
lemma cubeRank_strict {r n : ℕ} : StrictMono (cubeRank (r:=r) (n:=n)) := by
  intro a b hab
  rcases a with _|a <;> rcases b with _|b
  · exact False.elim (lt_irrefl (⊥ : Cube r n) hab)
  · change 0<starCount b+1; omega
  · exact False.elim (not_lt_bot hab)
  · have h : a<b := WithBot.coe_lt_coe.mp hab
    change starCount a+1<starCount b+1
    exact Nat.add_lt_add_right (starCount_strict h) 1

end Readdy
