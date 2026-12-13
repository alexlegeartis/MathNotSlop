import BarrierFiniteLower
open scoped BigOperators
namespace OSP.Erdos413

theorem fixed_template_lower {ι : Type*} [DecidableEq ι] (F P : Finset ι) (q a : ι → ℕ)
    (hd : Disjoint F P) (hq : ∀ i ∈ F ∪ P, q i ≠ 0)
    (hp : Set.Pairwise ((F ∪ P : Finset ι) : Set ι) (fun i j => (q i).Coprime (q j)))
    (ha : ∀ i ∈ F, a i < q i) (J : ι → Finset ℕ)
    (hJ : ∀ i ∈ P, J i ⊆ Finset.range (q i)) (N k : ℕ) :
    let A : ℝ := ∏ i ∈ F, 1 / q i
    let B : ℝ := ∏ i ∈ P, (1 - (J i).card / (q i : ℝ))
    let L : ℝ := ∑ t ∈ P.powersetCard (2*k+1), ∏ i ∈ t, (J i).card / (q i : ℝ)
    let E : ℝ := ∑ t ∈ P.powerset, if t.card ≤ 2*k+1 then
                ∏ i ∈ t, ((J i).card : ℝ) else 0
    N * (A * (B-L)) - E ≤
      ((Finset.range N).filter (fun n =>
        (∀ i ∈ F, n % q i = a i) ∧ (∀ i ∈ P, n % q i ∉ J i))).card := by
  classical
  let f (i : ι) (j : ℕ) : ℝ := if j = a i then 1 else 0
  let u (i : ι) (j : ℕ) : ℝ := if j ∈ J i then 1 else 0
  have hf i j : 0 ≤ f i j := by dsimp [f]; split <;> simp
  have hu i j : u i j ∈ Set.Icc (0:ℝ) 1 := by dsimp [u]; split <;> simp
  have hmf i (hi : i ∈ F) : residueMean q f i = 1 / q i := by
    simp [residueMean, f, Finset.mem_range.mpr (ha i hi)]
  have haf i (hi : i ∈ F) : residueMass q f i = 1 := by
    simp only [residueMass, abs_of_nonneg (hf _ _)]
    simp [f, Finset.mem_range.mpr (ha i hi)]
  have huSum i (hi : i ∈ P) : (∑ j ∈ Finset.range (q i), u i j) = (J i).card := by
    simp only [u, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hJ i hi)]
  have hmu i (hi : i ∈ P) : residueMean q u i = (J i).card / (q i : ℝ) := by
    rw [residueMean, huSum i hi]
  have hau i (hi : i ∈ P) : residueMass q u i = (J i).card := by
    simp only [residueMass, abs_of_nonneg (hu _ _).1, huSum i hi]
  have hfg n : (∏ i ∈ F, f i (n % q i)) = if ∀ i ∈ F, n % q i = a i then 1 else 0 := by
    by_cases h : ∀ i ∈ F, n % q i = a i
    · rw [if_pos h]
      exact Finset.prod_eq_one fun i hi => if_pos (h i hi)
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,he⟩ := h
      exact Finset.prod_eq_zero hi (if_neg he)
  have hug n : (∏ i ∈ P, (1-u i (n % q i))) = if ∀ i ∈ P, n % q i ∉ J i then 1 else 0 := by
    by_cases h : ∀ i ∈ P, n % q i ∉ J i
    · rw [if_pos h]
      exact Finset.prod_eq_one fun i hi => by dsimp only [u]; rw [if_neg (h i hi), sub_zero]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,he⟩ := h
      exact Finset.prod_eq_zero hi (by dsimp only [u]; rw [if_pos he, sub_self])
  have hg n : (∏ i ∈ F, f i (n % q i)) * ∏ i ∈ P, (1-u i (n % q i)) =
     if (∀ i ∈ F, n % q i = a i) ∧ (∀ i ∈ P, n % q i ∉ J i) then 1 else 0 := by
    rw [hfg,hug]
    by_cases h1 : ∀ i ∈ F, n % q i = a i
    · by_cases h2 : ∀ i ∈ P, n % q i ∉ J i
      · rw [if_pos h1, if_pos h2, if_pos (And.intro h1 h2), mul_one]
      · rw [if_pos h1, if_neg h2, mul_zero]
        exact (if_neg (fun h => h2 h.2)).symm
    · rw [if_neg h1, zero_mul]
      exact (if_neg (fun h => h1 h.1)).symm
  have hL : (∑ t ∈ P.powersetCard (2*k+1), ∏ i ∈ t, residueMean q u i) =
      ∑ t ∈ P.powersetCard (2*k+1), ∏ i ∈ t, (J i).card / (q i:ℝ) := by
    apply Finset.sum_congr rfl
    intro t ht
    exact Finset.prod_congr rfl (fun i hi => hmu i ((Finset.mem_powersetCard.mp ht).1 hi))
  have hE : (∑ t ∈ P.powerset, if t.card ≤ 2*k+1 then
          (∏ i ∈ F, residueMass q f i) * ∏ i ∈ t, residueMass q u i else 0) =
      ∑ t ∈ P.powerset, if t.card ≤ 2*k+1 then ∏ i ∈ t, ((J i).card:ℝ) else 0 := by
    simp only [Finset.prod_eq_one haf, one_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_congr rfl (fun i hi => hau i ((Finset.mem_powerset.mp ht) hi))]
  have hh := finite_lower_prescribed F P q hd hq hp f u N k
    (fun i _ j _ => hf i j) (fun i _ j _ => hu i j)
  dsimp only at hh ⊢
  have hB : (∏ i ∈ P, (1-residueMean q u i)) =
      ∏ i ∈ P, (1-(J i).card/(q i:ℝ)) :=
    Finset.prod_congr rfl (fun i hi => by rw [hmu i hi])
  have hA : (∏ i ∈ F, residueMean q f i) = ∏ i ∈ F, (1/(q i:ℝ)) :=
    Finset.prod_congr rfl (fun i hi => hmf i hi)
  rw [hA, hB, hL, hE] at hh
  simpa only [hg, Finset.sum_boole] using hh

#print axioms fixed_template_lower
end OSP.Erdos413
