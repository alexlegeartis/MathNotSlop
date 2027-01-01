import CompactChars
import Mobius
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
open Set Filter Topology Complex
noncomputable section
namespace Stroethoff
/-- Pseudohyperbolic distance as in Stroethoff (1993), p.1081. -/
def rho (m n:M) : ℝ := sSup {r | ∃ f:HInf, (∀ z:Disk, ‖hv f z‖≤1) ∧ m f=0 ∧ r=‖n f‖}
def part (m:M) : Set M := {n |rho m n<1}
def pull (L:M→Disk→M) (m:M) (F:M→ℂ) : ℂ→ℂ := extendF (fun z=>F (L m z))
@[simp] lemma pull_in (L:M→Disk→M) (m:M) (F:M→ℂ) (z:Disk) :
    pull L m F z.val=F (L m z) := extend_in _ _
/-- Standard Hoffman parametrization: the exact part, pointed at m, analytic
pullbacks of H∞ and locally uniform convergence along disk evaluations.
Stroethoff (1993), p.1081 and Lemma 5. The filter statement is the subnet
form needed for a compactness cluster point; no new existence claim is assumed. -/
structure HoffmanInput where
  L : M→Disk→M
  center : ∀ m, L m dzero=m
  range_eq : ∀ m, range (L m)=part m
  analytic : ∀ m f, AnalyticOnNhd ℂ (pull L m (fun n=>n f)) D
  convergence : ∀ (m:M) (f:HInf) (a:ℕ→Disk) (l:Filter ℕ), l.NeBot →
    Tendsto (ev∘a) l (𝓝 m) →
    TendstoLocallyUniformlyOn (fun i=>composed f (a i)) (pull L m (fun n=>n f)) l D
variable (P:HoffmanInput)
lemma pull_zero (m:M) (F:M→ℂ) : pull P.L m F 0=F m := by
  change pull P.L m F dzero.val=F m
  rw [pull_in,P.center]
include P
lemma part_const_Z (C:CoronaInput) {m:M} (hm:Corona m) : ∀ n∈part m, n Z=m Z := by
  let F:=pull P.L m (fun n=>n Z)
  have he : F 0=m Z := pull_zero P m _
  have hn : ∀ z∈D, ‖F z‖≤1 := fun z hz=>by
    change ‖F (⟨z,hz⟩:Disk).val‖≤1
    rw [show F (⟨z,hz⟩:Disk).val=(P.L m ⟨z,hz⟩) Z from pull_in ..]
    exact Z_bound C _
  have hmax : IsMaxOn (norm∘F) D 0 := by
    intro z hz
    change ‖F z‖≤‖F 0‖
    rw [he,corona_unit C hm]
    exact hn z hz
  have H := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0:ℂ) 1).isPreconnected D_open (P.analytic m Z).differentiableOn D_zero hmax
  intro n hn'
  obtain ⟨z,rfl⟩ : n∈range (P.L m) := (P.range_eq m).symm ▸ hn'
  have J := H z.property
  change F z.val=F 0 at J
  rw [he,show F z.val=(P.L m z) Z from pull_in ..] at J
  exact J
lemma part_corona (C:CoronaInput) {m:M} (hm:Corona m) : part m ⊆ {n| Corona n} := by
  intro n hn
  exact unit_corona (by rw [part_const_Z P C hm n hn,corona_unit C hm])
lemma parts_distinct (C:CoronaInput) {m n:M} (hm:Corona m) (hne:m Z≠n Z) : part m≠part n := by
  intro E
  have hn : n∈part n := by
    rw [←P.range_eq n]
    exact ⟨dzero,P.center n⟩
  exact hne (part_const_Z P C hm n (E.symm ▸ hn)).symm
end Stroethoff
