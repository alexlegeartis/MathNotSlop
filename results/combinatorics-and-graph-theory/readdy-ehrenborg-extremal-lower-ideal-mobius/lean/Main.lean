import Graded

namespace Readdy
open Finset

-- Exact 1992 hypotheses, included explicitly as a corollary of the stronger
-- theorem. Neither unimodality nor the full cover grading is needed in its proof.
def UnimodalRanks {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P] (g : RankData P) : Prop :=
    ∃ k≤g.R, (∀ i<k,(rankSet g i).card≤(rankSet g (i+1)).card) ∧
      ∀ i≥k,i<g.R→(rankSet g (i+1)).card≤(rankSet g i).card

theorem readdy1992_original {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
    (g : RankData P) (_hg : CoverGraded g) (hR : 0<g.R) (he : Eulerian g)
    (hN : ∀ i≤g.R,(rankSet g i).Nonempty) (hB : ∀ i<g.R,biregular g i) (_hU : UnimodalRanks g) :
    ∃ k<g.R,lowerIdeal (prefixIdeal g k) ∧
      ∀ I, lowerIdeal I→|(idealMu g I:ℝ)|≤|(idealMu g (prefixIdeal g k):ℝ)| :=
  eulerian_biregular_max hR he hN hB

-- The alternative universal reading is false even with every original
-- hypothesis, including all cover ranks and unimodality verified.
theorem readdy1992_universal_false :
    CoverGraded Fly.data ∧ Eulerian Fly.data ∧ (∀ i≤Fly.data.R,(rankSet Fly.data i).Nonempty) ∧
    (∀ i<Fly.data.R,biregular Fly.data i) ∧ UnimodalRanks Fly.data ∧
    lowerIdeal Fly.I ∧ (∀ k,Fly.I≠prefixIdeal Fly.data k) ∧
    ∀ J,lowerIdeal J→|(idealMu Fly.data J:ℝ)|≤|(idealMu Fly.data Fly.I:ℝ)| := by
  obtain ⟨he,hN,hB,hinc,hdec,hI,hnp,hm⟩:=Fly.doubled_butterfly_counterexample
  refine ⟨Fly.fly_graded,he,hN,hB,⟨4,by norm_num, hinc, ?_⟩,hI,hnp,hm⟩
  intro i hi hir
  rw [Fly.data_R] at hir
  have h : i=4 := by omega
  subst i; exact hdec

end Readdy

#print axioms Readdy.ideal_mu_unique
#print axioms Readdy.weighted_bound
#print axioms Readdy.weighted_max
#print axioms Readdy.eulerian_biregular_max
#print axioms Readdy.readdy1992_original
#print axioms Readdy.readdy1992_universal_false
#print axioms Readdy.Fly.reccheck
#print axioms Readdy.Fly.degreeCert
#print axioms Readdy.cube_graded
#print axioms Readdy.actual_cubeColumn
#print axioms Readdy.cube_total
#print axioms Readdy.diff_pos_neg
#print axioms Readdy.cube_ideal_optimum
#print axioms Readdy.cube_nonempty_prefix_unique
