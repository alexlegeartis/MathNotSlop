import AnchorCounts

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {V : Type*} [DecidableEq V]

def adjacentCandidates (E : Finset (Finset V)) (F : Finset V) :=
  F.biUnion (fun x => edgesThrough E {x})

def closeCandidates (E : Finset (Finset V)) (F G : Finset V) :=
  (F ×ˢ G).biUnion (fun z => if z.1=z.2 then ∅ else edgesThrough E {z.1,z.2})

theorem adjacent_bound (E : Finset (Finset V)) (F : Finset V) (d : ℕ)
    (hd : ∀ x : V, (edgesThrough E {x}).card ≤ d) :
    (adjacentCandidates E F).card ≤ F.card*d := by
  exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun x _ => hd x))).trans (by simp)

theorem close_bound (E : Finset (Finset V)) (F G : Finset V) (d : ℕ)
    (hd : ∀ x y : V, x ≠ y → (edgesThrough E {x,y}).card ≤ d) :
    (closeCandidates E F G).card ≤ F.card*G.card*d := by
  unfold closeCandidates
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _z ∈ F ×ˢ G, d := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : z.1=z.2
      · simp [h]
      · simpa only [if_neg h] using hd z.1 z.2 h
    _ = _ := by simp

variable {A B : Type*} [DecidableEq A] [DecidableEq B]
def extend (S : Finset A) (next : A → Finset B) : Finset (A × B) :=
  S.biUnion fun a => (next a).map ⟨Prod.mk a,fun _ _ h => congrArg Prod.snd h⟩

theorem mem_extend {S : Finset A} {next : A → Finset B} {a : A} {b : B} :
    (a,b) ∈ extend S next ↔ a ∈ S ∧ b ∈ next a := by
  constructor
  · intro h
    obtain ⟨a',ha',H⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b',hb',he⟩ := Finset.mem_map.mp H
    change (a',b')=(a,b) at he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact ⟨ha',hb'⟩
  · rintro ⟨ha,hb⟩
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem extend_bound (S : Finset A) (next : A → Finset B) (D : ℕ)
    (H : ∀ a ∈ S, (next a).card ≤ D) :
    (extend S next).card ≤ S.card*D := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ S, D := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [Finset.card_map] using H a ha
    _ = _ := by simp

variable (E : Finset (Finset V))
abbrev Edge (V : Type*) := Finset V

def walk2 : Finset (Edge V × Edge V) := extend E (adjacentCandidates E)
def walk3 : Finset ((Edge V × Edge V) × Edge V) :=
  extend (walk2 E) (fun p => adjacentCandidates E p.2)
def close3 : Finset ((Edge V × Edge V) × Edge V) :=
  extend (walk2 E) (fun p => closeCandidates E p.1 p.2)
def close4 : Finset (((Edge V × Edge V) × Edge V) × Edge V) :=
  extend (walk3 E) (fun p => closeCandidates E p.1.1 p.2)

theorem next_is_edge {E : Finset (Finset V)} {F G : Finset V}
    (h : G ∈ adjacentCandidates E F) : G ∈ E := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_filter.mp hi).1

theorem close3_bound (d₁ d₂ : ℕ)
    (u : ∀ F ∈ E, F.card=6)
    (h₁ : ∀ x : V, (edgesThrough E {x}).card≤d₁)
    (h₂ : ∀ x y : V, x≠y → (edgesThrough E {x,y}).card≤d₂) :
    (close3 E).card≤ E.card*(6*d₁)*(36*d₂) := by
  have h2 : (walk2 E).card ≤ E.card*(6*d₁) := by
    apply extend_bound
    intro F hF
    simpa [u F hF] using adjacent_bound E F d₁ h₁
  apply le_trans _ (Nat.mul_le_mul_right _ h2)
  apply extend_bound
  rintro ⟨F,G⟩ h
  obtain ⟨hf,hfg⟩ := mem_extend.mp h
  have hg := next_is_edge hfg
  simpa [u F hf,u G hg] using close_bound E F G d₂ h₂

theorem close4_bound (d₁ d₂ : ℕ)
    (u : ∀ F ∈ E, F.card=6)
    (h₁ : ∀ x : V, (edgesThrough E {x}).card≤d₁)
    (h₂ : ∀ x y : V, x≠y → (edgesThrough E {x,y}).card≤d₂) :
    (close4 E).card≤ E.card*(6*d₁)*(6*d₁)*(36*d₂) := by
  have h2 : (walk2 E).card ≤ E.card*(6*d₁) := by
    apply extend_bound
    intro F hF
    simpa [u F hF] using adjacent_bound E F d₁ h₁
  have h3 : (walk3 E).card ≤ E.card*(6*d₁)*(6*d₁) := by
    apply le_trans _ (Nat.mul_le_mul_right _ h2)
    apply extend_bound
    rintro ⟨F,G⟩ h
    obtain ⟨_,hfg⟩ := mem_extend.mp h
    have hg := next_is_edge hfg
    simpa [u G hg] using adjacent_bound E G d₁ h₁
  apply le_trans _ (Nat.mul_le_mul_right _ h3)
  apply extend_bound
  rintro ⟨⟨F,G⟩,J⟩ h
  obtain ⟨hfg,hgj⟩ := mem_extend.mp h
  obtain ⟨hf,_⟩ := mem_extend.mp hfg
  have hj := next_is_edge hgj
  simpa [u F hf,u J hj] using close_bound E F J d₂ h₂

#print axioms close3_bound
#print axioms close4_bound
end
end OSP.Erdos827
