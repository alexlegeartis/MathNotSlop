import Family
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
namespace Void
noncomputable section
open Set
abbrev Bit := ZMod 2
abbrev Pair (N : ℕ) := Fin N × Fin N
abbrev Trip (N : ℕ) := Fin N × Fin N × Fin N
abbrev Co (N : ℕ) := Trip N → Bit
variable {N : ℕ}
def closed2 (F : Fin N → Set P) (c : Co N) : Prop :=
  ∀ i j k l : Fin N, i < j → j < k → k < l →
   (∃ p, p ∈ F i ∧ p ∈ F j ∧ p ∈ F k ∧ p ∈ F l) →
   c (j,k,l) - c (i,k,l) + c (i,j,l) - c (i,j,k) = 0
def sameClass (F : Fin N → Set P) (c d : Co N) : Prop :=
  ∃ g : Pair N → Bit, ∀ i j k : Fin N, i < j → j < k → tri F i j k →
    c (i,j,k) - d (i,j,k) = g (j,k) - g (i,k) + g (i,j)
def Exterior (F : Fin N → Set P) := (⋃ i, F i)ᶜ
def Holes (F : Fin N → Set P) : Set (Set P) :=
  {S | Bornology.IsBounded S ∧ ∃ x ∈ Exterior F, connectedComponentIn (Exterior F) x = S}

/-- Finite convex nerve theorem and Alexander duality in degree two
over F₂, in cardinal form: classes of cocycles correspond to bit
vectors indexed by bounded complementary components. Cochains outside
increasing simplices are ignored. -/
def AlexanderNerve : Prop :=
  ∀ {n : ℕ} (F : Fin n → Set P), (∀ i, IsCompact (F i)) → (∀ i, Convex ℝ (F i)) →
    (∀ i, (F i).Nonempty) →
    ∃ h : ℕ, Nonempty (↥(Holes F) ≃ Fin h) ∧
      ∃ code : Co n → Fin h → Bit,
       (∀ c d, closed2 F c → closed2 F d → (code c = code d ↔ sameClass F c d)) ∧
       (∀ y, ∃ c, closed2 F c ∧ code c = y)

variable {t : ℕ} {F : Fin N → Set P}
def paint (f : Co t) : Co N := fun q =>
  if h : q.1.val < t ∧ t ≤ q.2.1.val ∧ q.2.1.val < 2*t ∧
      2*t ≤ q.2.2.val ∧ q.2.2.val < 3*t then
    f (⟨q.1.val,h.1⟩,⟨q.2.1.val-t,by omega⟩,⟨q.2.2.val-2*t,by omega⟩)
  else 0
lemma vanish (H : Rainbow F t) (f : Co t) {i j k l : Fin N}
    (hi : l ≠ i) (hj : l ≠ j) (hk : l ≠ k)
    {p : P} (a : p ∈ F i) (b : p ∈ F j) (c : p ∈ F k) (d : p ∈ F l) :
    paint f (i,j,k) = 0 := by
  unfold paint
  split
  · next h =>
      exact False.elim ((H.strict i j k l h.1 h.2.1 h.2.2.1 h.2.2.2.1 p a b c d).elim hi
        (fun h' => h'.elim hj hk))
  · rfl
lemma cocycle (H : Rainbow F t) (f : Co t) : closed2 F (paint f) := by
  rintro i j k l ij jk kl ⟨p,a,b,c,d⟩
  rw [vanish H f (by omega) (by omega) (by omega) b c d a,
      vanish H f (by omega) (by omega) (by omega) a c d b,
      vanish H f (by omega) (by omega) (by omega) a b d c,
      vanish H f (by omega) (by omega) (by omega) a b c d]
  simp
lemma recover (H : Rainbow F t) (ht : 3*t ≤ N) {f g : Co t}
    (he : ∀ i j k : Fin N, i < j → j < k → tri F i j k → paint f (i,j,k) = paint g (i,j,k)) :
    f=g := by
  funext ⟨i,j,k⟩
  let a : Fin N := ⟨i.val,by omega⟩
  let b : Fin N := ⟨t+j.val,by omega⟩
  let c : Fin N := ⟨2*t+k.val,by omega⟩
  have ha : a.val < t := i.isLt
  have hb : t ≤ b.val := by dsimp [b]; omega
  have hb' : b.val < 2*t := by dsimp [b]; omega
  have hc : 2*t ≤ c.val := by dsimp [c]; omega
  have hc' : c.val < 3*t := by dsimp [c]; omega
  have e := he a b c (by omega) (by omega) (H.hit a b c ha hb hb' hc)
  have cond : a.val<t ∧ t≤b.val ∧ b.val<2*t ∧ 2*t≤c.val ∧ c.val<3*t := ⟨ha,hb,hb',hc,hc'⟩
  simp only [paint, dif_pos cond] at e
  simpa [a,b,c] using e
