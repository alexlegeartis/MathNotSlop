import Smooth
import Boundary
open Filter Topology
namespace Larman
noncomputable section

abbrev W3 := ℝ × ℝ × ℝ
def projA (x : V) : W3 := (x.2.1,x.2.2.1,x.2.2.2)
def projB (x : V) : W3 := (x.1,x.2.1,x.2.2.2)
def argA (w : W3) : ℝ := 5-4*(w.2.1^2+w.2.2^2)
def radA (w : W3) : ℝ := (Real.sqrt (argA w)-1)/2-w.1^2
def radB (w : W3) : ℝ := 1-(w.1^2+w.2.1^2)-(w.1^2+w.2.1^2)^2-w.2.2^2
def graphA (σ : ℝ) (w : W3) : ℝ := σ*Real.sqrt (radA w)
def graphB (σ : ℝ) (w : W3) : ℝ := σ*Real.sqrt (radB w)

lemma argA_level {x : V} (h : F x=1) : argA (projA x) = (2*a x+1)^2 := by
  unfold argA projA
  change 5-4*b x=(2*a x+1)^2
  unfold F at h
  nlinarith
lemma radA_level {x : V} (h : F x=1) : radA (projA x)=x.1^2 := by
  rw [radA,argA_level h,Real.sqrt_sq (by linarith [a_nonneg x])]
  unfold a projA
  ring
lemma FA_of_sq {x : V} (ha : 0 ≤ argA (projA x)) (h : x.1^2=radA (projA x)) : F x=1 := by
  unfold radA at h
  change x.1^2=(Real.sqrt (argA (projA x))-1)/2-x.2.1^2 at h
  have he : Real.sqrt (argA (projA x))=2*a x+1 := by unfold a; linarith
  have hs := Real.sq_sqrt ha
  rw [he] at hs
  have harg : argA (projA x)=5-4*b x := rfl
  rw [harg] at hs
  unfold F
  nlinarith
lemma radB_level {x : V} (h : F x=1) : radB (projB x)=x.2.2.1^2 := by
  unfold F a b at h
  unfold radB projB
  nlinarith
lemma FB_of_sq {x : V} (h : x.2.2.1^2=radB (projB x)) : F x=1 := by
  unfold radB projB at h
  unfold F a b
  nlinarith

lemma graphA_smooth (σ : ℝ) (w : W3) (ha : 0 < argA w) (hr : 0 < radA w) :
    ContDiffAt ℝ ⊤ (graphA σ) w := by
  have harg : ContDiff ℝ ⊤ argA := by unfold argA; fun_prop
  have hsq : ContDiff ℝ ⊤ (fun w : W3 => w.1^2) := by fun_prop
  have hR : ContDiffAt ℝ ⊤ radA w := by
    exact ((((harg.contDiffAt.sqrt ha.ne').sub contDiffAt_const).div_const 2).sub hsq.contDiffAt)
  exact (contDiffAt_const.mul (hR.sqrt hr.ne'))
lemma graphB_smooth (σ : ℝ) (w : W3) (hr : 0 < radB w) :
    ContDiffAt ℝ ⊤ (graphB σ) w := by
  have hR : ContDiff ℝ ⊤ radB := by unfold radB; fun_prop
  exact contDiffAt_const.mul (hR.contDiffAt.sqrt hr.ne')
lemma exists_sign {t : ℝ} (h : t ≠ 0) : ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ 0 < σ*t := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨-1,Or.inr rfl,by linarith⟩
  · exact ⟨1,Or.inl rfl,by linarith⟩
lemma sign_sqrt {σ t R : ℝ} (hs : σ=1 ∨ σ= -1) (ht : 0 < σ*t) (hR : 0 ≤ R) :
    t=σ*Real.sqrt R ↔ t^2=R := by
  constructor
  · intro h
    rw [h,mul_pow,Real.sq_sqrt hR]
    rcases hs with h|h <;> rw [h] <;> ring
  · intro h
    rw [← h,Real.sqrt_sq_eq_abs]
    rcases hs with rfl|rfl
    · have hp : 0<t := by linarith
      rw [abs_of_pos hp,one_mul]
    · have hp : t<0 := by linarith
      rw [abs_of_neg hp]; ring

def ALocalGraph (x : V) : Prop :=
  ∃ f : W3 → ℝ, ContDiffAt ℝ ⊤ f (projA x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ frontier K ↔ y.1=f (projA y)
def BLocalGraph (x : V) : Prop :=
  ∃ f : W3 → ℝ, ContDiffAt ℝ ⊤ f (projB x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ frontier K ↔ y.2.2.1=f (projB y)
theorem A_graph {x : V} (hx : F x=1) (hne : x.1 ≠ 0) : ALocalGraph x := by
  obtain ⟨σ,hσ,hpos⟩ := exists_sign hne
  have ha : 0 < argA (projA x) := by rw [argA_level hx]; have h := a_nonneg x; positivity
  have hr : 0 < radA (projA x) := by rw [radA_level hx]; exact sq_pos_of_ne_zero hne
  refine ⟨graphA σ,graphA_smooth σ _ ha hr,?_⟩
  have hcA : Continuous (fun x : V => argA (projA x)) := by unfold argA projA; fun_prop
  have hcR : Continuous (fun x : V => radA (projA x)) := by unfold radA argA projA; fun_prop
  have hcS : Continuous (fun x : V => σ*x.1) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hcA).mem_nhds ha,
    (isOpen_lt continuous_const hcR).mem_nhds hr,
    (isOpen_lt continuous_const hcS).mem_nhds hpos] with y harg hrad hsign
  have harg' : 0 < argA (projA y) := harg
  have hrad' : 0 < radA (projA y) := hrad
  have hs' : 0 < σ*y.1 := hsign
  rw [frontier_level]
  change (F y=1 ↔ y.1=σ*Real.sqrt (radA (projA y)))
  rw [sign_sqrt hσ hs' hrad'.le]
  exact ⟨fun h => (radA_level h).symm,FA_of_sq harg'.le⟩
theorem B_graph {x : V} (hx : F x=1) (hne : x.2.2.1 ≠ 0) : BLocalGraph x := by
  obtain ⟨σ,hσ,hpos⟩ := exists_sign hne
  have hr : 0 < radB (projB x) := by rw [radB_level hx]; exact sq_pos_of_ne_zero hne
  refine ⟨graphB σ,graphB_smooth σ _ hr,?_⟩
  have hcR : Continuous (fun x : V => radB (projB x)) := by unfold radB projB; fun_prop
  have hcS : Continuous (fun x : V => σ*x.2.2.1) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hcR).mem_nhds hr,
    (isOpen_lt continuous_const hcS).mem_nhds hpos] with y hrad hsign
  have hr' : 0 < radB (projB y) := hrad
  have hs' : 0 < σ*y.2.2.1 := hsign
  rw [frontier_level]
  change (F y=1 ↔ y.2.2.1=σ*Real.sqrt (radB (projB y)))
  rw [sign_sqrt hσ hs' hr'.le]
  exact ⟨fun h => (radB_level h).symm,FB_of_sq⟩

def swapA (x : V) : V := (x.2.1,x.1,x.2.2.1,x.2.2.2)
def swapB (x : V) : V := (x.1,x.2.1,x.2.2.2,x.2.2.1)
lemma F_swapA (x : V) : F (swapA x)=F x := by unfold F a b swapA; ring
lemma F_swapB (x : V) : F (swapB x)=F x := by unfold F a b swapB; ring
lemma swapA_involutive : Function.Involutive swapA := by rintro ⟨a,b,c,d⟩; rfl
lemma swapB_involutive : Function.Involutive swapB := by rintro ⟨a,b,c,d⟩; rfl
lemma swapA_cont : Continuous swapA := by unfold swapA; fun_prop
lemma swapB_cont : Continuous swapB := by unfold swapB; fun_prop
theorem smooth_boundary {x : V} (hx : x ∈ frontier K) :
    ALocalGraph x ∨ ALocalGraph (swapA x) ∨ BLocalGraph x ∨ BLocalGraph (swapB x) := by
  rw [frontier_level] at hx
  change F x=1 at hx
  by_cases h1 : x.1=0
  · by_cases h2 : x.2.1=0
    · by_cases h3 : x.2.2.1=0
      · have h4 : x.2.2.2 ≠ 0 := by
          intro h4
          norm_num [F,a,b,h1,h2,h3,h4] at hx
        exact Or.inr (Or.inr (Or.inr (B_graph ((F_swapB x).trans hx) h4)))
      · exact Or.inr (Or.inr (Or.inl (B_graph hx h3)))
    · exact Or.inr (Or.inl (A_graph ((F_swapA x).trans hx) h2))
  · exact Or.inl (A_graph hx h1)
end
end Larman
