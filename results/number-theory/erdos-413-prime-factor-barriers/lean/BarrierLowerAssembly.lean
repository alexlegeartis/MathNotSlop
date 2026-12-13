import BarrierDrawLower
import BarrierRelativeTail
import BarrierExactVector
import BarrierResidueCard
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace OSP.Erdos413

attribute [-instance] Fintype.decidableForallFintype
open scoped Classical in
theorem finite_exact_vector_analytic_lower {P J : Type*} [Fintype P] [Fintype J]
    [DecidableEq P] [DecidableEq J] (label : P → ℕ → Option J) (rep : P → J → ℕ)
    (code : ∀ p r j, label p r = some j ↔ r = rep p j)
    (q : P → ℕ) (hq : ∀ p, Fintype.card J < q p)
    (hp : Pairwise (fun i j => (q i).Coprime (q j)))
    (hrepr : ∀ p j, rep p j < q p) (counts : J → ℕ) (N k : ℕ)
    (δ e : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    let m := Fintype.card J
    let B (p : P) := 1 - (m : ℝ) / q p
    let W (p : P) := (1 / (q p : ℝ)) / B p
    let R := ∑ p, W p
    let K := ∑ j, counts j
    let A := (∏ p, B p) * (R ^ K * (1-(K : ℝ)^2 * ((∑ p, W p ^ 2) / R^2)) /
        ∏ j, ((counts j).factorial : ℝ))
    let S := templates (P := P) counts
    0 < R →
    (∀ t ∈ S, (∑ s ∈ (vacant t).powersetCard (2*k+1), ∏ p ∈ s, (m : ℝ)/(q p:ℝ)) ≤
      δ * (∏ p, B p)) →
    (∑ t ∈ S, ∑ s ∈ (vacant t).powerset, if s.card ≤ 2*k+1 then
       ∏ p ∈ s, (m : ℝ) else 0) ≤ e →
    N * ((1-δ)*A) - e ≤ (((Finset.range N).filter
         (fun n => exactCounts (fun p => label p (n % q p)) counts)).card : ℝ) := by
  classical
  dsimp only
  intro hR ht he
  let m := Fintype.card J
  let v (p : P) := 1 - (m : ℝ) / q p
  let u (p : P) := 1 / (q p : ℝ)
  let A (t : P → Option J) := ∏ p ∈ occupied t, u p
  let B (t : P → Option J) := ∏ p ∈ vacant t, v p
  let L (t : P → Option J) := ∑ s ∈ (vacant t).powersetCard (2*k+1),
     ∏ p ∈ s, (m : ℝ)/(q p:ℝ)
  let E (t : P → Option J) := ∑ s ∈ (vacant t).powerset, if s.card ≤ 2*k+1 then
     ∏ p ∈ s, (m : ℝ) else 0
  have Hq (p : P) : 0 < q p := (Nat.zero_le _).trans_lt (hq p)
  have Hv (p : P) : 0 < v p := by
    change 0 < 1 - (m : ℝ) / q p
    rw [sub_pos, div_lt_iff₀ (Nat.cast_pos.mpr (Hq p)), one_mul, Nat.cast_lt]
    exact hq p
  have Hvu (p : P) : v p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Hv p).le, sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have Hu (p : P) : 0 ≤ u p := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hc p : ((Finset.range (q p)).filter (fun r => (label p r).isSome)).card = m :=
    marked_residues_card (label p) (rep p) (q p) (hrepr p) (code p)
  have CRT := finite_exact_vector_lower label rep code q Hq hp hrepr counts N k
  dsimp only at CRT
  simp_rw [hc] at CRT
  have H := template_exact_weight_lower counts u v Hu Hv hR
  dsimp only at H
  refine (aggregate_relative_lower (templates counts) A B L E N δ _ e
    (Nat.cast_nonneg _) hδ.2 (fun t _ => Finset.prod_nonneg (fun p _ => Hu p)) ?_ H he).trans CRT
  intro t hts
  have hh := relative_tail_from_whole_vacancy t v Hvu (L t) δ hδ.1 (ht t hts)
  -- Rearrange B − tail ≥ (1−δ) B.
  change L t ≤ δ * B t
  change (1-δ) * B t ≤ B t - L t at hh
  rw [sub_mul, one_mul] at hh
  linarith

#print axioms finite_exact_vector_analytic_lower
end OSP.Erdos413
