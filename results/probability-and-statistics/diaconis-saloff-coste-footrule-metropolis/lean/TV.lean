import Chain
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open Set Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

/-- Total variation on the finite state space is the supremum (equivalently
maximum, since there are finitely many events) of absolute event differences. -/
def tv {α:Type*} (p q:α→ℝ):ℝ := sSup (Set.range (fun A:Finset α=>|eventMass p A-eventMass q A|))
lemma mass_diff_abs {α:Type*} [Fintype α] {p q:α→ℝ} (hp:Prob p) (hq:Prob q) (A:Finset α):
    |eventMass p A-eventMass q A|≤1 := by
  apply abs_le.mpr
  constructor <;> linarith only [mass_nonneg hp A,mass_le_one hp A,mass_nonneg hq A,mass_le_one hq A]
lemma tv_test {α:Type*} [Fintype α] {p q:α→ℝ} (hp:Prob p) (hq:Prob q) (A:Finset α):
    |eventMass p A-eventMass q A|≤tv p q := by
  unfold tv
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro z ⟨B,rfl⟩
    exact mass_diff_abs hp hq B
  · exact ⟨A,rfl⟩
lemma tv_le_one {α:Type*} [Fintype α] {p q:α→ℝ} (hp:Prob p) (hq:Prob q):tv p q≤1 := by
  unfold tv
  apply csSup_le
  · exact ⟨_,⟨(∅:Finset α),rfl⟩⟩
  · rintro z ⟨B,rfl⟩
    exact mass_diff_abs hp hq B
lemma tv_nonneg {α:Type*} [Fintype α] {p q:α→ℝ} (hp:Prob p) (hq:Prob q):0≤tv p q :=
  (abs_nonneg _).trans (tv_test hp hq ∅)

def dId (n:ℕ) (θ:ℝ) (t:ℕ):ℝ:=tv (law n θ t) (pi θ)
lemma dId_le_one {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1) (t:ℕ):dId n θ t≤1:=
  tv_le_one (law_prob hn hθ h1 t) (pi_prob hθ)
lemma dId_nonneg {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1) (t:ℕ):0≤dId n θ t:=
  tv_nonneg (law_prob hn hθ h1 t) (pi_prob hθ)

/-- Actual identity-start total variation distance bound at every raw proposal
count. This is the original exact quantitative statement for m=2*k. -/
theorem lower_bound (n k t:ℕ) {θ:ℝ} (hθ:0<θ) (h1:θ<1) (hn:0<n) (hk:2*k≤n):
    1-((1+θ^2)^k)⁻¹-(t:ℝ)/(n:ℝ)^2*exitCoefficient θ (2*k)≤dId n θ t := by
  have hL:=law_prefix_survival hn hθ h1 (2*k) t
  have hP:=pi_prefix n k hθ hk
  have H := (le_abs_self (eventMass (law n θ t) (prefixSet n (2*k))-eventMass (pi θ) (prefixSet n (2*k)))).trans
    (tv_test (law_prob hn hθ h1 t) (pi_prob hθ) (prefixSet n (2*k)))
  unfold dId
  rw [div_mul_eq_mul_div,←mul_div_assoc] at *
  linarith only [hL,hP,H]

/-- Same statement with the source's even prefix size m and fully displayed
constant. -/
theorem exact_original_bound (n m t:ℕ) {θ:ℝ} (hθ:0<θ) (h1:θ<1)
    (hm:2≤m) (hmn:m≤n) (hev:Even m):
    1-((1+θ^2)^(m/2))⁻¹-(t:ℝ)/(n:ℝ)^2*(2*(m:ℝ)*θ^2/(1-θ^2)+4*θ^2/(1-θ^2)^2)≤dId n θ t := by
  obtain ⟨k,hk⟩:=hev
  have E:m=2*k:=by omega
  rw [E,show 2*k/2=k by omega]
  exact lower_bound n k t hθ h1 (by omega) (by omega)

#print axioms tv_test
#print axioms tv_le_one
#print axioms lower_bound
#print axioms exact_original_bound
end
end Footrule
