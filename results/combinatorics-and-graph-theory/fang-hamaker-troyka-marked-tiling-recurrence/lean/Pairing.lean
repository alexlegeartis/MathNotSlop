import Count

namespace FHT
open Finset
noncomputable section

/-- A pairing of the first k positions with k distinct tail positions.
The tail is indexed in reverse spatial order, consistently with Shape. -/
abbrev Pairing (n : ℕ) := Σ k : Fin (n+1), Fin k.val ↪ Fin (n-k.val)

theorem dom_le {n : ℕ} (w : Shape n) : dom w.1 ≤ n := by
  have hw := w.2
  unfold weight at hw
  omega

theorem tail_length {n : ℕ} (w : Shape n) : w.1.length = n - dom w.1 := by
  have hw := w.2
  unfold weight at hw
  omega

/-- Send each label to the actual position of its domino. -/
def labelPosition {n : ℕ} (t : Tiling n) : Fin (dom t.1.1) ↪ Fin t.1.1.length :=
  t.2.symm.toEmbedding.trans
    ((posRank t.1.1 true).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)

theorem labelPosition_range {n : ℕ} (t : Tiling n) (j : Fin t.1.1.length) :
    (∃ i, labelPosition t i = j) ↔ t.1.1.get j = true := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (posRank t.1.1 true (t.2.symm i)).2
  · intro h
    let x : Pos t.1.1 true := ⟨j,h⟩
    refine ⟨t.2 ((posRank t.1.1 true).symm x), ?_⟩
    change (posRank t.1.1 true (t.2.symm (t.2 ((posRank t.1.1 true).symm x)))).val = j
    have hp := t.2.symm_apply_apply ((posRank t.1.1 true).symm x)
    rw [hp, (posRank t.1.1 true).apply_symm_apply]

def toPair {n : ℕ} (t : Tiling n) : Pairing n :=
  ⟨⟨dom t.1.1, Nat.lt_succ_of_le (dom_le t.1)⟩,
    (labelPosition t).trans (finCongr (tail_length t.1)).toEmbedding⟩

@[simp] theorem toPair_dom {n : ℕ} (t : Tiling n) : (toPair t).1.val = dom t.1.1 := rfl
@[simp] theorem toPair_pos {n : ℕ} (t : Tiling n) (i : Fin (dom t.1.1)) :
    ((toPair t).2 i).val = (labelPosition t i).val := rfl

/-- Natural-number image of the embedded labels; unlike dependent types,
this can be used to compare pairings before transporting their indices. -/
def pairImage {n : ℕ} (p : Pairing n) : Set ℕ := Set.range (fun i => (p.2 i).val)

theorem pairImage_toPair {n : ℕ} (t : Tiling n) (j : Fin t.1.1.length) :
    j.val ∈ pairImage (toPair t) ↔ t.1.1.get j = true := by
  rw [← labelPosition_range t j]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,Fin.ext h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,congrArg Fin.val h⟩

theorem toPair_injective (n : ℕ) : Function.Injective (@toPair n) := by
  intro t u h
  have hk : dom t.1.1 = dom u.1.1 := congrArg (fun p : Pairing n => p.1.val) h
  have hl : t.1.1.length = u.1.1.length := by
    rw [tail_length t.1,tail_length u.1,hk]
  have hw : t.1.1 = u.1.1 := by
    apply List.ext_get hl
    intro j h1 h2
    have H := congrArg pairImage h
    have hh := pairImage_toPair t ⟨j,h1⟩
    have hh' := pairImage_toPair u ⟨j,h2⟩
    rw [H] at hh
    have he : (t.1.1.get ⟨j,h1⟩ = true) ↔ (u.1.1.get ⟨j,h2⟩ = true) :=
      hh.symm.trans hh'
    cases h₁ : t.1.1.get ⟨j,h1⟩ <;> cases h₂ : u.1.1.get ⟨j,h2⟩ <;> simp_all
  rcases t with ⟨w,p⟩
  rcases u with ⟨v,q⟩
  have e : w = v := Subtype.ext hw
  subst v
  have he : (toPair (⟨w,p⟩ : Tiling n)).2 = (toPair (⟨w,q⟩ : Tiling n)).2 := by
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  have hpq : p.symm = q.symm := by
    apply Equiv.ext
    intro i
    have hi := congrArg (fun f : Fin (dom w.1) ↪ Fin (n-dom w.1) => f i) he
    change (finCongr (tail_length w)) (labelPosition ⟨w,p⟩ i) =
      (finCongr (tail_length w)) (labelPosition ⟨w,q⟩ i) at hi
    have hj := (finCongr (tail_length w)).injective hi
    apply (posRank w.1 true).injective
    exact Subtype.ext hj
  have : p = q := by simpa using congrArg Equiv.symm hpq
  subst q
  rfl

/-- Decode the shape of an embedding: precisely its image positions are dominoes. -/
def pairWord {n : ℕ} (p : Pairing n) : List Bool :=
  List.ofFn (fun j : Fin (n-p.1.val) => decide (j ∈ Set.range p.2))

@[simp] theorem pairWord_length {n : ℕ} (p : Pairing n) :
    (pairWord p).length = n-p.1.val := by simp [pairWord]

theorem pairWord_get {n : ℕ} (p : Pairing n) (j : Fin (pairWord p).length) :
    (pairWord p).get j = true ↔ (finCongr (pairWord_length p)) j ∈ Set.range p.2 := by
  change (List.ofFn (fun j : Fin (n-p.1.val) => decide (j ∈ Set.range p.2)))[j.val] = true ↔ _
  rw [List.getElem_ofFn]
  simp only [decide_eq_true_eq]
  rfl

/-- Every embedding label has exactly one true tile, and every true tile
has exactly one embedding label. -/
def pairPosEquiv {n : ℕ} (p : Pairing n) : Fin p.1.val ≃ Pos (pairWord p) true := by
  let f : Fin p.1.val → Pos (pairWord p) true := fun i =>
    ⟨(finCongr (pairWord_length p)).symm (p.2 i), by
      rw [pairWord_get]
      simp⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply p.2.injective
    exact (finCongr (pairWord_length p)).symm.injective (congrArg Subtype.val h)
  · intro j
    obtain ⟨i,hi⟩ := (pairWord_get p j.1).mp j.2
    exact ⟨i, Subtype.ext ((finCongr (pairWord_length p)).injective (by simpa [f] using hi))⟩

theorem pairWord_dom {n : ℕ} (p : Pairing n) : dom (pairWord p) = p.1.val := by
  have h := Fintype.card_congr (pairPosEquiv p)
  simpa [pos_card,dom] using h.symm

def pairShape {n : ℕ} (p : Pairing n) : Shape n :=
  ⟨pairWord p, by
    rw [weight,pairWord_length,pairWord_dom]
    have := p.1.isLt
    omega⟩

/-- The order-respecting domino rank is sent to its original embedding label. -/
def fromPair {n : ℕ} (p : Pairing n) : Tiling n :=
  ⟨pairShape p,
    (posRank (pairWord p) true).trans ((pairPosEquiv p).symm.trans
      (finCongr (pairWord_dom p).symm))⟩

theorem pair_ext {n : ℕ} {p q : Pairing n} (hk : p.1.val = q.1.val)
    (hi : ∀ i : Fin p.1.val, (p.2 i).val = (q.2 (finCongr hk i)).val) : p = q := by
  rcases p with ⟨k,e⟩
  rcases q with ⟨l,f⟩
  have hkl : k = l := Fin.ext hk
  subst l
  congr
  apply Function.Embedding.ext
  intro i
  exact Fin.ext (hi i)

theorem toPair_fromPair {n : ℕ} (p : Pairing n) : toPair (fromPair p) = p := by
  apply pair_ext (pairWord_dom p)
  intro i
  change (labelPosition (fromPair p) i).val = (p.2 (finCongr (pairWord_dom p) i)).val
  change ((posRank (pairWord p) true) ((posRank (pairWord p) true).symm
      (pairPosEquiv p (finCongr (pairWord_dom p) i)))).val.val = _
  rw [Equiv.apply_symm_apply]
  rfl

def tilingPairEquiv (n : ℕ) : Tiling n ≃ Pairing n :=
  Equiv.ofBijective toPair ⟨toPair_injective n, fun p => ⟨fromPair p,toPair_fromPair p⟩⟩

end
end FHT
