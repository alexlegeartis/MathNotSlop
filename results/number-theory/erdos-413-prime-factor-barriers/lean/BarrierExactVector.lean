import BarrierVectorCRT
open scoped BigOperators
namespace OSP.Erdos413

attribute [-instance] Fintype.decidableForallFintype
open scoped Classical in
theorem finite_exact_vector_lower {P J : Type*} [Fintype P] [Fintype J] [DecidableEq P]
    [DecidableEq J] (label : P → ℕ → Option J) (rep : P → J → ℕ)
    (code : ∀ p r j, label p r = some j ↔ r = rep p j)
    (q : P → ℕ) (hq : ∀ p, 0 < q p)
    (hp : Pairwise (fun i j => (q i).Coprime (q j)))
    (hrepr : ∀ p j, rep p j < q p) (counts : J → ℕ) (N k : ℕ) :
    let actual (n : ℕ) (p : P) := label p (n % q p)
    let marked (p : P) := (Finset.range (q p)).filter (fun r => (label p r).isSome)
    let lower (t : P → Option J) : ℝ :=
      let A : ℝ := ∏ p ∈ occupied t, (1/(q p:ℝ))
      let B : ℝ := ∏ p ∈ vacant t, (1-(marked p).card/(q p:ℝ))
      let L : ℝ := ∑ s ∈ (vacant t).powersetCard (2*k+1), ∏ p ∈ s, (marked p).card/(q p:ℝ)
      let E : ℝ := ∑ s ∈ (vacant t).powerset, if s.card ≤ 2*k+1 then
                ∏ p ∈ s, ((marked p).card:ℝ) else 0
      N * (A * (B-L)) - E
    (∑ t ∈ templates (P := P) counts, lower t) ≤
      ((Finset.range N).filter (fun n => exactCounts (actual n) counts)).card := by
  classical
  dsimp only
  apply exact_vector_lower_from_templates
  intro t ht
  have ha (p : P) (h : p ∈ occupied t) : ((t p).map (rep p)).getD 0 < q p := by
    have hh := (Finset.mem_filter.mp h).2
    cases he : t p with
    | none => simp [he] at hh
    | some j => simpa [he] using hrepr p j
  have h := fixed_template_lower (occupied t) (vacant t) q
    (fun p => ((t p).map (rep p)).getD 0) (present_absent t)
    (fun p _ => (hq p).ne') (fun p _ q _ h => hp h)
    ha (fun p => (Finset.range (q p)).filter (fun r => (label p r).isSome))
    (fun p _ => Finset.filter_subset _ _) N k
  dsimp only at h
  refine h.trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnN, hmatch⟩ := (@Finset.mem_filter ℕ _ _ _ _).mp hn
  exact (@Finset.mem_filter ℕ _ _ _ _).mpr ⟨hnN, (template_matches_residues t label rep code q n hq).2 hmatch⟩

#print axioms finite_exact_vector_lower
end OSP.Erdos413
