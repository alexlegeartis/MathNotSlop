import Bodies

namespace Baz
variable {E M Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [MetricSpace Z]

/-- Every lift of every vertex reachable from p shares its exterior
coordinate if p has a diameter neighbour (including the zero-step path). -/
lemma common_exterior {d : ℝ} (A : WB E d) (P : E → M) (Q : E → Z)
    (pyth : ∀ x y, dist x y ^ 2 = dist (P x) (P y) ^ 2 + dist (Q x) (Q y) ^ 2)
    (F : Set M) (hF : F ⊆ P '' A.K)
    {p q : M} (hnear : ∃ r ∈ F, dist p r = d)
    (hpath : Relation.ReflTransGen (fun u v => u ∈ F ∧ v ∈ F ∧ dist u v = d) p q)
    {x : E} (hx : x ∈ A.K) (hpx : P x = p) :
    ∀ y ∈ A.K, P y = q → Q x = Q y := by
  have edge : ∀ a ∈ A.K, ∀ b ∈ A.K, dist (P a) (P b) = d → Q a = Q b := by
    intro a ha b hb he
    have hh := pyth a b
    rw [he] at hh
    have hs := pow_le_pow_left₀ dist_nonneg (A.bound a ha b hb) 2
    apply dist_eq_zero.mp
    have hn : 0 ≤ dist (Q a) (Q b) := dist_nonneg
    nlinarith
  induction hpath with
  | refl =>
    intro y hy hpy
    obtain ⟨r, hr, hpr⟩ := hnear
    obtain ⟨z, hz, hpz⟩ := hF hr
    exact (edge x hx z hz (by rw [hpx, hpz, hpr])).trans
      (edge y hy z hz (by rw [hpy, hpz, hpr])).symm
  | tail _ step ih =>
    intro y hy hpy
    obtain ⟨hu, _, huv⟩ := step
    obtain ⟨z, hz, hpz⟩ := hF hu
    exact (ih z hz hpz).trans (edge z hz y hy (by rw [hpz, hpy, huv]))
end Baz
