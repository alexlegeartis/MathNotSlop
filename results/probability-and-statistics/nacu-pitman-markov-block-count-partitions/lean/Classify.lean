import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import CountHistory
import GeneralNorm
import Sample
open scoped ENNReal
open MeasureTheory Filter
namespace EPPF

theorem classification (N : NacuInput) (P : Law) (R : PaintLaw) (h : Represents R P) :
    Markov P ↔ Gibbs P ∨ OneAtom R ∨ TwoOrDust R := by
  rw [markov_iff_single N P]
  constructor
  · intro hs
    by_cases H3 : Possible R 3
    · left
      have hp : PairsPos P := fun a b => p_pos_of_possible R P h [a,b]
        (by simpa using possible_mono R (show 2≤3 by omega) H3)
      have h3 : TriplesPos P := fun a b c => p_pos_of_possible R P h [a,b,c] (by simpa using H3)
      exact gibbs_of_three P hs hp h3
    · right
      by_cases H2 : Possible R 2
      · exact Or.inr (two_of_possible_two R P h hs H2 H3)
      · exact Or.inl (one_of_not_possible_two R H2)
  · rintro (g|o|t)
    · exact single_gibbs g
    · exact single_one R P h o
    · exact single_two R P h t

theorem rising_pos (α : ℝ) (hα : α<1) (a : ℕ) : 0<rising α a := by
  unfold rising
  apply Finset.prod_pos
  intro i hi
  have E : 0≤(i:ℝ) := by positivity
  linarith

theorem normalized_is_gibbs (P : Law) (g : NormalizedGibbs P) : Gibbs P := by
  obtain ⟨V,hV,H⟩ := g
  rcases H with H|⟨α,hα,H⟩
  · refine ⟨fun _=>1,V,rfl,fun _=>zero_lt_one,hV,?_⟩
    intro l
    rw [List.prod_map_one,mul_one]
    exact H l
  · exact ⟨rising α,V,by simp [rising],rising_pos α hα,hV,H⟩

theorem classification_normalized (N : NacuInput) (P : Law) (R : PaintLaw) (h : Represents R P) :
    Markov P ↔ NormalizedGibbs P ∨ OneAtom R ∨ TwoOrDust R := by
  rw [classification N P R h]
  exact ⟨fun H=>H.elim (fun g=>Or.inl (normalized_gibbs_general R P h g)) Or.inr,
    fun H=>H.elim (fun g=>Or.inl (normalized_is_gibbs P g)) Or.inr⟩

theorem classification_all (N : NacuInput) (K : KingmanInput) (P : Law) :
    Markov P ↔ NormalizedGibbs P ∨
      (∃ R : PaintLaw, Represents R P ∧ (OneAtom R ∨ TwoOrDust R)) := by
  obtain ⟨R,hR⟩ := K.1 P
  constructor
  · intro H
    rcases (classification_normalized N P R hR).mp H with H|H
    · exact Or.inl H
    · exact Or.inr ⟨R,hR,H⟩
  · rintro (H|⟨R,hR,H⟩)
    · exact (markov_iff_single N P).mpr (single_gibbs (normalized_is_gibbs P H))
    · exact (classification_normalized N P R hR).mpr (Or.inr H)

theorem one_dust_iff (R : PaintLaw) (o : OneAtom R) :
    InfiniteBlocks R ↔ ∀ᵐ s ∂R.μ, 0<s.2 := by
  constructor
  · intro H
    filter_upwards [H,o] with s h ho
    exact h.elim id (fun hc=>False.elim (ho (hc 2)))
  · intro H
    exact H.mono fun s h=>Or.inl h

theorem two_inf_one (R : PaintLaw) (h : TwoOrDust R) (hi : InfiniteBlocks R) :
    OneAtom R := by
  filter_upwards [h,hi] with s ht hi
  intro c2
  rcases hi with hd|hcap
  · rcases ht.2 with z|c1
    · exact hd.ne' z
    · exact c1 fun i hi=>c2 i (by omega)
  · exact ht.1 (hcap 3)

theorem infinite_classification (N : NacuInput) (P : Law) (R : PaintLaw) (h : Represents R P)
    (S : SampleLaw R P) (D : Diverges S) :
    Markov P ↔ NormalizedGibbs P ∨ (OneAtom R ∧ ∀ᵐ s ∂R.μ, 0<s.2) := by
  have hi := (diverges_iff S).mp D
  constructor
  · intro H
    rcases (classification_normalized N P R h).mp H with g|o|t
    · exact Or.inl g
    · exact Or.inr ⟨o,(one_dust_iff R o).mp hi⟩
    · have o := two_inf_one R t hi
      exact Or.inr ⟨o,(one_dust_iff R o).mp hi⟩
  · rintro (g|⟨o,_⟩)
    · exact (classification_normalized N P R h).mpr (Or.inl g)
    · exact (classification_normalized N P R h).mpr (Or.inr (Or.inl o))

theorem dustfree_positive_three (R : PaintLaw) (hi : InfiniteBlocks R) (hd : DustFree R) :
    Possible R 3 := by
  letI : IsProbabilityMeasure R.μ := R.prob
  have H : ∀ᵐ s ∂R.μ, capacity s.1 3 := by
    filter_upwards [hi,hd] with s hi hd
    exact hi.elim (fun h=>False.elim (h.ne' hd)) (fun H=>H 3)
  intro hbad
  have Z : ∀ᵐ s ∂R.μ, False := (H.and hbad).mono fun _ h=>h.2 h.1
  have E : R.μ=0 := by simpa using Z
  have M := R.prob.measure_univ
  rw [E] at M
  simp at M

theorem dustfree_affirmative (N : NacuInput) (P : Law) (R : PaintLaw) (h : Represents R P)
    (S : SampleLaw R P) (D : Diverges S) (hd : DustFree R) (m : Markov P) :
    NormalizedGibbs P := by
  have hs := (markov_iff_single N P).mp m
  have ht := dustfree_positive_three R ((diverges_iff S).mp D) hd
  have hp : PairsPos P := fun a b => p_pos_of_possible R P h [a,b]
    (by simpa using possible_mono R (show 2≤3 by omega) ht)
  have h3 : TriplesPos P := fun a b c=>p_pos_of_possible R P h [a,b,c] (by simpa using ht)
  exact normalized_gibbs_of_three P hs hp h3

-- EPPF conclusion of Pitman's Theorem 4.6 in the nontrivial dust-free,
-- infinitely many blocks regime; mixture identification is that known theorem.
def Pitman46Form (P : Law) : Prop :=
  ∃ α : ℝ, 0≤α ∧ α<1 ∧ ∃ V : ℕ→ℕ→ℝ, (∀ n k, 0≤V n k) ∧
    ∀ l, P.p l=V (total l) l.length*(l.map (rising α)).prod

def Pitman46Input : Prop :=
  ∀ (P : Law) (R : PaintLaw), Represents R P → ∀ S : SampleLaw R P,
    Diverges S → DustFree R → Gibbs P → Pitman46Form P

theorem pitman_dustfree (N : NacuInput) (T : Pitman46Input) (P : Law) (R : PaintLaw)
    (h : Represents R P) (S : SampleLaw R P) (D : Diverges S) (hd : DustFree R) (m : Markov P) :
    Pitman46Form P :=
  T P R h S D hd (normalized_is_gibbs P (dustfree_affirmative N P R h S D hd m))
end EPPF
