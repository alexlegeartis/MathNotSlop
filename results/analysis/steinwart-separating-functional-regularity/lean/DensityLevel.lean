import DomainGeometry
import LocalGlobal

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def mass (f : Lp ℝ p ν) : ℝ := ∫ x, f x ∂ν

theorem mass_add (x y : Lp ℝ p ν) : mass ν p (x+y) = mass ν p x + mass ν p y := by
  rw [mass,integral_congr_ae (Lp.coeFn_add x y)]
  exact integral_add (dens_integrable ν p x) (dens_integrable ν p y)

theorem mass_smul (c : ℝ) (x : Lp ℝ p ν) : mass ν p (c • x) = c * mass ν p x := by
  rw [mass,integral_congr_ae (Lp.coeFn_smul c x)]
  exact integral_const_mul c _

theorem mass_sub (x y : Lp ℝ p ν) : mass ν p (x-y) = mass ν p x - mass ν p y := by
  rw [mass,integral_congr_ae (Lp.coeFn_sub x y)]
  exact integral_sub (dens_integrable ν p x) (dens_integrable ν p y)

def unitDensity : Lp ℝ p ν := densIndicator ν p univ MeasurableSet.univ

theorem unitDensity_mem : unitDensity ν p ∈ Densities ν p :=
  densIndicator_mem ν p univ MeasurableSet.univ (by simp)

theorem unitDensity_ae : ⇑(unitDensity ν p) =ᵐ[ν] fun _ => 1 := by
  simpa [unitDensity] using densIndicator_ae ν p univ MeasurableSet.univ

theorem vector_bound {f : Lp ℝ p ν} (hf : f ∈ boundedSpace ν p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖f x‖ ≤ C := by
  change MemLp f ∞ ν at hf
  let f' := hf.toLp f
  refine ⟨‖f'‖,norm_nonneg _,?_⟩
  filter_upwards [hf.coeFn_toLp, Example.ae_norm_Linf f'] with x hx hy
  rw [← hx]
  exact hy

/-- A level admits a bounded density uniformly positive almost everywhere:
    take a small mixture of the constant density and one of opposite sign. -/
theorem positive_level (D : Family (Lp ℝ p ν)) (hB : D.B = Densities ν p)
    (hI : D.J = interior (D.G '' D.B)) (r : ℝ) (hr : r ∈ D.J) :
    ∃ y ∈ D.B, D.Z r y = 0 ∧ ∃ η > 0, ∀ᵐ x ∂ν, η ≤ y x := by
  let z := unitDensity ν p
  have hz : z ∈ D.B := by rw [hB]; exact unitDensity_mem ν p
  obtain ⟨a,b,ha,hb,hsub,m,hm,p',hp,hma,hbp⟩ := D.brackets hI r hr
  have hmneg := (D.neg r hr m hm).2 (hma.trans ha)
  have hppos := (D.pos r hr p' hp).2 (hb.trans hbp)
  by_cases hz0 : D.Z r z = 0
  · exact ⟨z,hz,hz0,1,by norm_num,(unitDensity_ae ν p).mono (fun x hx => by rw [hx])⟩
  · have hopp : ∃ f ∈ D.B, D.Z r z * D.Z r f < 0 := by
      rcases lt_or_gt_of_ne hz0 with hn|hn
      · exact ⟨p',hp,mul_neg_of_neg_of_pos hn hppos⟩
      · exact ⟨m,hm,mul_neg_of_pos_of_neg hn hmneg⟩
    obtain ⟨f,hf,hopp⟩ := hopp
    let u := D.Z r z
    let v := D.Z r f
    have hu : u ≠ 0 := hz0
    have hv : v ≠ 0 := fun h => by dsimp [v] at h; rw [h,mul_zero] at hopp; exact (lt_irrefl _ hopp)
    let c := |v| / (|u|+|v|)
    let d := |u| / (|u|+|v|)
    have hden : 0 < |u|+|v| := add_pos (abs_pos.mpr hu) (abs_pos.mpr hv)
    have hc : 0 < c := div_pos (abs_pos.mpr hv) hden
    have hd : 0 < d := div_pos (abs_pos.mpr hu) hden
    have hsum : c+d=1 := by dsimp [c,d]; field_simp; ring
    let y := c • z + d • f
    have hy : y ∈ D.B := D.convexB hz hf hc.le hd.le hsum
    refine ⟨y,hy,?_,c,hc,?_⟩
    · change D.Z r (c • z+d • f) = 0
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      change c*u+d*v = 0
      have hh : u*v < 0 := hopp
      rcases mul_neg_iff.mp hh with ⟨hu',hv'⟩|⟨hu',hv'⟩
      · dsimp [c,d]
        rw [abs_of_pos hu',abs_of_neg hv']
        ring
      · dsimp [c,d]
        rw [abs_of_neg hu',abs_of_pos hv']
        ring
    · have hfn : ∀ᵐ x ∂ν, 0 ≤ f x := (show f ∈ Densities ν p by rwa [← hB]).1
      filter_upwards [Lp.coeFn_add (c • z) (d • f), Lp.coeFn_smul c z,Lp.coeFn_smul d f,
        unitDensity_ae ν p,hfn] with x h₁ h₂ h₃ h₄ h₅
      change c ≤ (c • z+d • f : Lp ℝ p ν) x
      rw [h₁,Pi.add_apply,h₂,h₃]
      change c ≤ c*z x+d*f x
      rw [show z x = 1 from h₄,mul_one]
      linarith [mul_nonneg hd.le h₅]

theorem level_zero_iff (D : Family (Lp ℝ p ν)) (r : ℝ) (hr : r ∈ D.J)
    (x : Lp ℝ p ν) (hx : x ∈ D.B) : D.G x = r ↔ D.Z r x = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy (D.Z r x) 0 with hz | hz | hz
    · exact (lt_irrefl _ (h ▸ (D.neg r hr x hx).1 hz)).elim
    · exact hz
    · exact (lt_irrefl _ (h ▸ (D.pos r hr x hx).1 hz)).elim
  · intro h
    rcases lt_trichotomy (D.G x) r with hz|hz|hz
    · linarith [(D.neg r hr x hx).2 hz]
    · exact hz
    · linarith [(D.pos r hr x hx).2 hz]

/-- Directly reprove the level-span lemma for the bounded-density domain,
    using the actual L∞ perturbation. -/
theorem density_levelSpan (D : Family (Lp ℝ p ν)) (hB : D.B = Densities ν p)
    (hI : D.J = interior (D.G '' D.B)) : D.LevelSpan := by
  intro r hr x
  constructor
  · intro hx
    refine ⟨Submodule.span_mono (fun _ hy => hy.1) hx,?_⟩
    apply (show x ∈ (D.Z r).ker from ?_)
    exact (Submodule.span_le.2 (fun y hy => (level_zero_iff ν p D r hr y hy.1).1 hy.2)) hx
  · rintro ⟨hx,hker⟩
    obtain ⟨y,hy,hy0,η,hη,hyη⟩ := positive_level ν p D hB hI r hr
    have hy' : y ∈ Densities ν p := by rwa [← hB]
    have hyL : y ∈ Submodule.span ℝ (D.Level r) :=
      Submodule.subset_span ⟨hy,(level_zero_iff ν p D r hr y hy).2 hy0⟩
    rw [hB] at hx
    have hxb := span_le_bounded ν p hx
    have hyb : y ∈ boundedSpace ν p := hy'.2.2
    let w := x - mass ν p x • y
    have hwb : w ∈ boundedSpace ν p :=
      (boundedSpace ν p).sub_mem hxb ((boundedSpace ν p).smul_mem _ hyb)
    have hwMass : mass ν p w = 0 := by
      dsimp [w]
      rw [mass_sub,mass_smul,show mass ν p y = 1 from hy'.2.1,mul_one,sub_self]
    have hw0 : D.Z r w = 0 := by
      dsimp [w]
      rw [map_sub,map_smul,hker,hy0,smul_zero,sub_zero]
    obtain ⟨C,hC,hwC⟩ := vector_bound ν p hwb
    let t := η/(C+1)
    have ht : 0 < t := div_pos hη (by linarith)
    let z := y + t • w
    have hz : z ∈ Densities ν p := by
      refine ⟨?_,?_,?_⟩
      · filter_upwards [Lp.coeFn_add y (t • w),Lp.coeFn_smul t w,hyη,hwC] with u h₁ h₂ h₃ h₄
        change 0 ≤ (y + t • w : Lp ℝ p ν) u
        rw [h₁,Pi.add_apply,h₂]
        change 0 ≤ y u + t*w u
        rw [Real.norm_eq_abs] at h₄
        have hneg : -C ≤ w u := by linarith [neg_le_abs (w u)]
        have hprod : t*(C+1) = η := by dsimp [t]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left hneg ht.le]
      · change mass ν p z = 1
        dsimp [z]
        rw [mass_add,mass_smul,hwMass,show mass ν p y = 1 from hy'.2.1,mul_zero,add_zero]
      · exact (boundedSpace ν p).add_mem hyb ((boundedSpace ν p).smul_mem _ hwb)
    have hz' : z ∈ D.B := by rwa [hB]
    have hz0 : D.Z r z = 0 := by dsimp [z]; rw [map_add,map_smul,hy0,hw0,smul_zero,add_zero]
    have hzL : z ∈ Submodule.span ℝ (D.Level r) :=
      Submodule.subset_span ⟨hz',(level_zero_iff ν p D r hr z hz').2 hz0⟩
    have htw : t • w ∈ Submodule.span ℝ (D.Level r) := by
      have h := Submodule.sub_mem _ hzL hyL
      have heq : z-y = t • w := by dsimp [z]; abel
      rwa [heq] at h
    have hwL : w ∈ Submodule.span ℝ (D.Level r) := by
      have h := Submodule.smul_mem (Submodule.span ℝ (D.Level r)) t⁻¹ htw
      rwa [inv_smul_smul₀ ht.ne'] at h
    have hh := Submodule.add_mem _ hwL (Submodule.smul_mem _ (mass ν p x) hyL)
    have heq : w + mass ν p x • y = x := by dsimp [w]; abel
    rwa [heq] at hh

end
end Steinwart
