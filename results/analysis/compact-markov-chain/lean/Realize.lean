import Forest
import Layer
import Mathlib.Topology.Instances.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace CompactChain
open Set
noncomputable section

def encodeC (i : Color) : ℕ := (Fintype.equivFin Color i).val
lemma encode_inj : Function.Injective encodeC := fun _ _ h =>
  (Fintype.equivFin Color).injective (Fin.ext h)
abbrev Palette := ↥(Set.range encodeC)
def paletteEquiv : Color ≃ Palette := Equiv.ofInjective encodeC encode_inj
abbrev Space (e : Data ↪ ℕ) := Palette × _root_.Layer.W e

variable (e : Data ↪ ℕ)
def loc : Option Data → _root_.Layer.W e
  | none => _root_.Layer.tip e
  | some a => _root_.Layer.point e a

def locEquiv : Option Data ≃ _root_.Layer.W e := Equiv.ofBijective (loc e) (by
  constructor
  · rintro (_|a) (_|b) h
    · rfl
    · exact False.elim (_root_.Layer.pos_ne e b (congrArg Subtype.val h.symm))
    · exact False.elim (_root_.Layer.pos_ne e a (congrArg Subtype.val h))
    · exact congrArg some (_root_.Layer.pos_inj e (congrArg Subtype.val h))
  · intro x
    rcases _root_.Layer.casesW e x with rfl|⟨a,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some a,rfl⟩)
def realizeEquiv : State ≃ Space e := Equiv.prodCongr paletteEquiv (locEquiv e)
lemma space_countable : Countable (Space e) := (realizeEquiv e).surjective.countable
lemma space_compact : CompactSpace (Space e) := by
  letI : Fintype Palette := Fintype.ofEquiv Color paletteEquiv
  letI := _root_.Layer.compact e
  infer_instance
lemma space_borel : borel (Space e) = ⊤ := by
  letI := space_countable e
  exact borel_eq_top_of_countable
lemma color_sep (x y : State) (h : x.1 ≠ y.1) :
    1 ≤ dist (realizeEquiv e x) (realizeEquiv e y) := by
  rw [Prod.dist_eq]
  exact le_trans (Nat.pairwise_one_le_dist (show encodeC x.1 ≠ encodeC y.1 from
    fun he => h (encode_inj he))) (le_max_left _ _)
lemma dense_live [Infinite Data] :
    DenseRange (fun p : Color × Data => realizeEquiv e (p.1,some p.2)) :=
  paletteEquiv.surjective.denseRange.prodMap (_root_.Layer.dense e)

def trunc (L : ℕ) : Option Data → Option Data
  | none => none
  | some a => if a.1 ≤ L then some a else none

lemma trunc_cont {Y : Type} [TopologicalSpace Y] (L : ℕ) (f : Option Data → Y) :
    Continuous (fun x => f (trunc L ((locEquiv e).symm x))) := by
  apply _root_.Layer.finite_cont e
  let B := Σ k : Fin (L+1), Point k.val
  let v : B → Data := fun b => ⟨b.1.val,b.2⟩
  apply (Set.finite_range v).subset
  rintro ⟨k,p⟩ h
  by_cases hk : k ≤ L
  · exact ⟨⟨⟨k,by omega⟩,p⟩,rfl⟩
  exfalso
  apply h
  change f (trunc L ((locEquiv e).symm (locEquiv e (some ⟨k,p⟩)))) =
    f (trunc L ((locEquiv e).symm (locEquiv e none)))
  simp [trunc,hk]

lemma transfer_sum (f : State → ℝ) (r : ℝ) (h : HasSum f r) :
    HasSum (fun x => f ((realizeEquiv e).symm x)) r :=
  (realizeEquiv e).symm.hasSum_iff.mpr h
end
end CompactChain
