import Lower
import DegreeFive
import Mathlib.SetTheory.Cardinal.Finite
namespace FA

theorem eval_nonempty {V : Type*} (s : V→NonemptyWord) {P : Pattern V} (h : P≠[]) :
    eval s P≠[] := by
  cases P with
  | nil => exact False.elim (h rfl)
  | cons a P =>
    cases a with
    | inl c => simp [eval]
    | inr v =>
      change (s v).val ++ eval s P ≠ []
      intro h'
      exact (s v).property (List.append_eq_nil_iff.mp h').1

/-- Literal finite degree of ambiguity, not just a cardinal bound allowing
infinite fibres. The maximal count is attained by a nonempty terminal word. -/
def PatternDegree {V : Type*} (P : Pattern V) (k : ℕ) : Prop :=
  (∀ t : Word, Finite (Fibre (fun s : V→NonemptyWord=>eval s P) t) ∧
    Nat.card (Fibre (fun s : V→NonemptyWord=>eval s P) t)≤k) ∧
  ∃ t : Word,t≠[] ∧ Nat.card (Fibre (fun s : V→NonemptyWord=>eval s P) t)=k

theorem count_of_embeddings {V : Type*} {P : Pattern V} (hp : P≠[]) {k : ℕ} (hk : 0<k)
    (H : ExactlyDegree (fun s : V→NonemptyWord=>eval s P) k) : PatternDegree P k := by
  let F := fun s : V→NonemptyWord=>eval s P
  change (∀ t,Finite (Fibre F t) ∧ Nat.card (Fibre F t)≤k) ∧
    ∃ t,t≠[] ∧ Nat.card (Fibre F t)=k
  have Hup (t : Word) : Finite (Fibre F t) ∧ Nat.card (Fibre F t)≤k := by
    obtain ⟨e⟩ := H.1 t
    exact ⟨Finite.of_injective e e.injective,by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective e e.injective⟩
  refine ⟨Hup,?_⟩
  obtain ⟨t,⟨e⟩⟩ := H.2
  obtain ⟨hF,hup⟩ := Hup t
  letI : Finite (Fibre F t) := hF
  have hlo : k≤Nat.card (Fibre F t) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective e e.injective
  let z := e ⟨0,hk⟩
  have ht : t≠[] := by rw [←z.property]; exact eval_nonempty z.val hp
  exact ⟨t,ht,le_antisymm hup hlo⟩

/-- Full stated family of actual nonerasing patterns, with every variable occurring.
The two abstract MS results are proved internally and supplied in Complete.lean. -/
theorem literal_family (B : MSBound) (S : MSShape) (r : ℕ) :
    pattern r≠[] ∧ (∀ v : Var r,Sum.inr v∈pattern r) ∧ PatternDegree (pattern r) (2^r+1) :=
  ⟨pattern_nonempty r,all_variables r,
    count_of_embeddings (pattern_nonempty r) (Nat.succ_pos _) (literal_exact B S r)⟩

theorem family (B : MSBound) (S : MSShape) (r : ℕ) (_hr : 1≤r) :
    ∃ P : Pattern (Var r),P≠[] ∧ (∀ v : Var r,Sum.inr v∈P) ∧ PatternDegree P (2^r+1) :=
  ⟨pattern r,literal_family B S r⟩

/-- Freydenberger Question 6: a finite degree outside all 2^m 3^n,
already attained by the concrete r=2 pattern. -/
theorem freydenberger (B : MSBound) (S : MSShape) :
    ∃ P : Pattern (Var 2),P≠[] ∧ (∀ v : Var 2,Sum.inr v∈P) ∧
      ∃ k : ℕ,PatternDegree P k ∧ (∀ m n : ℕ,k≠2^m*3^n) := by
  obtain ⟨hn,ha,hd⟩ := literal_family B S 2
  exact ⟨pattern 2,hn,ha,5,hd,AmbiguityBridge.five_not_product⟩

end FA
