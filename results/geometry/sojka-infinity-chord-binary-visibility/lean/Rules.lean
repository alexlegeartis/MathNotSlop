import Data
import ClauseAux
open Set
open scoped RealInnerProductSpace
namespace SOJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

structure Mand (S : Set E) where
  seq : ℕ → E
  sub : range seq ⊆ S
  dense : S ⊆ closure (range seq)

theorem mand_exist {S : Set E} (h : S.Nonempty) : Nonempty (Mand S) := by
  obtain ⟨a,hs,hd⟩ := dense_seq_set h
  exact ⟨⟨a,hs,hd⟩⟩

abbrev PointSlot (P : Type*) := ℕ ⊕ (P × ℕ)

-- A dummy variable supplies the same framework for mandatory-only tests.
abbrev Var (P Q : Type*) := Option ((P × ℕ) ⊕ (Q × ℕ))

def pointVar : PointSlot P → Var P Q
  | .inl _ => none
  | .inr i => some (.inl i)

def planeVar (j : Q × ℕ) : Var P Q := some (.inr j)

def pointAt {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S)
    (s : PointSlot P) (b : Bool) : E :=
  match s with
  | .inl n => B.seq n
  | .inr (i,n) => if b then A.plus i n else D.p i+D.p i-A.plus i n

def normalAt {D : Data E P Q} (A : Samples D) (j : Q×ℕ) (b : Bool) : E :=
  if b then A.minusDual j.1 j.2 else -A.minusDual j.1 j.2

inductive Rule (P Q : Type*)
  | point : PointSlot P → Rule P Q
  | pair : PointSlot P → PointSlot P → Rule P Q
  | plane : PointSlot P → (Q×ℕ) → Rule P Q

def ruleVar1 : Rule P Q → Var P Q
  | .point s | .pair s _ | .plane s _ => pointVar s

def ruleVar2 : Rule P Q → Var P Q
  | .point s => pointVar s
  | .pair _ t => pointVar t
  | .plane _ j => planeVar j

def good {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (H : Set E)
    (r : Rule P Q) (b c : Bool) : Prop :=
  match r with
  | .point s => pointAt A B s b ∈ H ∧ ∀ i, pointAt A B s b ∈ D.U i
  | .pair s t => ∀ i, segment ℝ (pointAt A B s b) (pointAt A B t c) ⊆ D.U i
  | .plane s j => ⟪normalAt A j c,pointAt A B s b - D.q j.1⟫ ≤ 1

def Valid {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (H : Set E)
    (σ : Var P Q → Bool) : Prop :=
  ∀ r, good A B H r (σ (ruleVar1 r)) (σ (ruleVar2 r))

abbrev Bad {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (H : Set E) :=
  {u : Rule P Q × Bool × Bool // ¬good A B H u.1 u.2.1 u.2.2}

def ClauseSat {D : Data E P Q} {A : Samples D} {S : Set E} {B : Mand S} {H : Set E}
    (σ : Var P Q → Bool) (k : Bad A B H) : Prop :=
  σ (ruleVar1 k.val.1) = !k.val.2.1 ∨ σ (ruleVar2 k.val.1) = !k.val.2.2

theorem clause_exact {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (H : Set E)
    (σ : Var P Q → Bool) : Valid A B H σ ↔ ∀ k : Bad A B H, ClauseSat σ k := by
  constructor
  · intro h k
    rcases k with ⟨⟨r,b,c⟩,hb⟩
    have hh := h r
    change σ (ruleVar1 r) = !b ∨ σ (ruleVar2 r) = !c
    cases b <;> cases c <;> cases h1 : σ (ruleVar1 r) <;> cases h2 : σ (ruleVar2 r) <;>
      simp_all
  · intro h r
    by_contra hb
    let k : Bad A B H := ⟨(r,σ (ruleVar1 r),σ (ruleVar2 r)),hb⟩
    have hk := h k
    change σ (ruleVar1 r) = !(σ (ruleVar1 r)) ∨ σ (ruleVar2 r) = !(σ (ruleVar2 r)) at hk
    cases h1 : σ (ruleVar1 r) <;> cases h2 : σ (ruleVar2 r) <;> simp_all

/-- Exact compactness of the binary tests, even for an infinite index set. -/
theorem finite_test {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (H : Set E) :
    (∃ σ, Valid A B H σ) ↔
    ∀ F : Finset (Bad A B H), ∃ σ, ∀ k ∈ F, ClauseSat σ k := by
  constructor
  · rintro ⟨σ,hσ⟩ F
    exact ⟨σ,fun k _=>(clause_exact A B H σ).mp hσ k⟩
  · intro h
    obtain ⟨σ,hσ⟩ := ClauseAux.compact_clauses
      (fun k : Bad A B H => ruleVar1 k.val.1)
      (fun k => ruleVar2 k.val.1)
      (fun k => !k.val.2.1) (fun k => !k.val.2.2) h
    exact ⟨σ,(clause_exact A B H σ).mpr hσ⟩

def selected {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (σ : Var P Q → Bool) : Set E :=
  range (fun s : PointSlot P => pointAt A B s (σ (pointVar s)))

theorem selected_mand {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (σ : Var P Q → Bool) :
    range B.seq ⊆ selected A B σ := by
  rintro x ⟨n,rfl⟩
  exact ⟨.inl n,rfl⟩

theorem selected_in_H {D : Data E P Q} {A : Samples D} {S : Set E} {B : Mand S} {H : Set E}
    {σ : Var P Q → Bool} (h : Valid A B H σ) : selected A B σ ⊆ H := by
  rintro x ⟨s,rfl⟩
  exact (h (.point s)).1

theorem selected_in_U {D : Data E P Q} {A : Samples D} {S : Set E} {B : Mand S} {H : Set E}
    {σ : Var P Q → Bool} (h : Valid A B H σ) (i : P) : selected A B σ ⊆ D.U i := by
  rintro x ⟨s,rfl⟩
  exact (h (.point s)).2 i

theorem selected_visible {D : Data E P Q} {A : Samples D} {S : Set E} {B : Mand S} {H : Set E}
    {σ : Var P Q → Bool} (h : Valid A B H σ) (i : P) :
    ∀ x ∈ selected A B σ, ∀ y ∈ selected A B σ, segment ℝ x y ⊆ D.U i := by
  rintro x ⟨s,rfl⟩ y ⟨t,rfl⟩
  exact h (.pair s t) i

theorem selected_plane {D : Data E P Q} {A : Samples D} {S : Set E} {B : Mand S} {H : Set E}
    {σ : Var P Q → Bool} (h : Valid A B H σ) (j : Q×ℕ) :
    ∀ x ∈ selected A B σ, ⟪normalAt A j (σ (planeVar j)),x-D.q j.1⟫ ≤ 1 := by
  rintro x ⟨s,rfl⟩
  exact h (.plane s j)

end SOJ
