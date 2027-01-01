import SourceParis
import Companion
import Lambert
namespace PoweredCatalan
open Filter Topology Real TouchPeak
noncomputable section

/-- Literal normalizer in the pinned note, with h(n)=n/W(n/e) for n>0.
The real exponent 3/2 is represented by Real.rpow. -/
def pinnedNormalizer (n:ℕ) : ℝ :=
  exp (((n:ℝ)-h n)*log (h n)+2*h n-2) /
    (√(2*π)*(h n)^(3/2:ℝ)*√(lambert n+1))

lemma pinned_norm_eq (n:ℕ) : pinnedNormalizer n=normalizer n := by
  rw [normalizer_eq,pinnedNormalizer,←log_lambert,TouchPeak.peakExp]
  have E : (h n)^(3/2:ℝ)=h n*√(h n) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (TouchPeak.pos n),Real.rpow_one,
      ←Real.sqrt_eq_rpow]
  rw [E]
  have F : ((n:ℝ)-h n)*log (h n)+2*h n-2 = -2+phi n (h n) := by unfold phi;ring
  rw [F,exp_add]
  ring

/-- Full precise equivalent for the literal 1--23--4 avoiders, with only
Callan's recurrence, classical Stirling, and Paris's Touchard asymptotic
as explicit independently published mathematical inputs. -/
theorem full_original (H:ParisSource) (J:StirlingInput) (K:CallanInput) :
    Tendsto (fun n:ℕ=>(avoidCount n:ℝ)/pinnedNormalizer n) atTop (𝓝 1) := by
  simpa only [pinned_norm_eq] using powered_asymptotic (paris_shift (source_to_raw H) J) J K

/-- The companion 23--1--4 asymptotic, using precisely the previously proved
Beaton–Britt Wilf-equivalence as a fourth input. -/
theorem full_companion (H:ParisSource) (J:StirlingInput) (K:CallanInput) (L:BBInput) :
    Tendsto (fun n:ℕ=>(otherCount n:ℝ)/pinnedNormalizer n) atTop (𝓝 1) := by
  simpa only [pinned_norm_eq] using other_asymptotic (paris_shift (source_to_raw H) J) J K L
end
end PoweredCatalan

#print axioms TouchPeak.unique_lambert
#print axioms TouchPeak.h_lambert
#print axioms PoweredCatalan.pinned_norm_eq
#print axioms PoweredCatalan.full_original
#print axioms PoweredCatalan.full_companion
#print axioms PoweredCatalan.coeff_identity
#print axioms PoweredCatalan.moment_identity
#print axioms PoweredCatalan.paris_shift
#print axioms PoweredCatalan.source_to_raw
#print axioms CatalanConv.quotient_limit
