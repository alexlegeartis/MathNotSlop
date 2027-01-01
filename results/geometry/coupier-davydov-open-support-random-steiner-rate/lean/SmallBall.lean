import CapGood
import Mathlib.MeasureTheory.Measure.Support
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

def q {d : ℕ} (ν : Measure (Sphere d)) (a : Sphere d) (θ s : ℝ) : ℝ :=
  sInf ((fun u => ν.real (ball u s)) '' cap a θ)

lemma q_nonneg {d} (ν : Measure (Sphere d)) (a : Sphere d) (θ s : ℝ) :
    0≤q ν a θ s :=
  le_csInf ((show (cap a θ).Nonempty from ⟨a,center_mem_cap a θ⟩).image _) (by
    rintro z ⟨u,hu,rfl⟩; exact measureReal_nonneg)

lemma q_le_mass {d} (ν : Measure (Sphere d)) (a : Sphere d) (θ s : ℝ)
    {u : Sphere d} (hu : u∈cap a θ) : q ν a θ s≤ν.real (ball u s) :=
  csInf_le ⟨0,by rintro z ⟨v,hv,rfl⟩; exact measureReal_nonneg⟩ ⟨u,hu,rfl⟩

lemma q_mono {d} (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (a : Sphere d) (θ : ℝ) :
    Monotone (q ν a θ) := by
  intro s t hst
  apply le_csInf ((show (cap a θ).Nonempty from ⟨a,center_mem_cap a θ⟩).image _)
  rintro z ⟨u,hu,rfl⟩
  exact (q_le_mass ν a θ s hu).trans (measureReal_mono (ball_subset_ball hst))

lemma q_pos {d} (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (a : Sphere d) (θ s : ℝ)
    (hs : 0<s) (hcap : cap a θ⊆ν.support) : 0<q ν a θ s := by
  classical
  have hc : cap a θ⊆⋃ u∈cap a θ, ball u (s/3) := by
    intro x hx
    exact mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨hx,mem_ball_self (by linarith)⟩⟩
  obtain ⟨F,hF,hfin,hcover⟩ := (cap_compact a θ).elim_finite_subcover_image
    (c:=fun u=>ball u (s/3)) (fun _ _=>isOpen_ball) hc
  have hne : F.Nonempty := by
    obtain ⟨x,hx⟩ := mem_iUnion.1 (hcover (center_mem_cap a θ))
    exact ⟨x,(mem_iUnion.1 hx).choose⟩
  obtain ⟨u,hu,hmin⟩ := hfin.toFinset.exists_min_image (fun u=>ν.real (ball u (s/3)))
    (by simpa using hne)
  have hu' : u∈F := by simpa using hu
  have hmpos : 0<ν.real (ball u (s/3)) := by
    have hm : 0 < ν (ball u (s/3)) := (Measure.mem_support_iff_forall u).1 (hcap (hF hu')) _ (ball_mem_nhds _ (by linarith))
    exact ENNReal.toReal_pos hm.ne' (measure_ne_top ν _)
  refine hmpos.trans_le (le_csInf ((show (cap a θ).Nonempty from ⟨a,center_mem_cap a θ⟩).image _) ?_)
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨w,hw⟩ := mem_iUnion.1 (hcover hv)
  obtain ⟨hwF,hvw⟩ := mem_iUnion.1 hw
  have hsub : ball w (s/3)⊆ball v s := by
    intro x hx
    rw [mem_ball] at hx hvw ⊢
    have h := dist_triangle x w v
    rw [dist_comm w v] at h
    linarith
  exact (hmin w (by simpa using hwF)).trans (measureReal_mono hsub)

lemma q_le_one {d} (ν : Measure (Sphere d)) [IsProbabilityMeasure ν] (a : Sphere d) (θ s : ℝ) :
    q ν a θ s≤1 := (q_le_mass ν a θ s (center_mem_cap a θ)).trans measureReal_le_one

lemma unit_inner_dist_sq {d} (a u : Sphere d) :
    dist u a ^ 2 = 2 - 2*⟪(a:E d),(u:E d)⟫ := by
  change dist (u:E d) (a:E d)^2=_
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,a.property,u.property]
  have h := real_inner_comm (a:E d) (u:E d)
  linarith

theorem cap_from_open_support {d} (ν : Measure (Sphere d))
    (hopen : (interior ν.support).Nonempty) :
    ∃ a : Sphere d, ∃ θ : ℝ, 0<θ ∧ θ≤Real.pi/4 ∧ cap a θ⊆ν.support := by
  obtain ⟨a,ha⟩ := hopen
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have hcos : ∀ᶠ θ : ℝ in 𝓝 (0:ℝ), 1-r^2/2<Real.cos θ := by
    apply (Real.continuous_cos.continuousAt.eventually (Ioi_mem_nhds _))
    simp; positivity
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp hcos
  let θ := min (η/2) (Real.pi/4)
  have hθ : 0<θ := lt_min (by linarith) (by positivity)
  have hθπ : θ≤Real.pi/4 := min_le_right _ _
  have hθη : θ<η := (min_le_left _ _).trans_lt (by linarith)
  have hct := hηsub (show θ∈ball (0:ℝ) η by simpa [mem_ball,Real.dist_eq,abs_of_nonneg hθ.le] using hθη)
  refine ⟨a,θ,hθ,hθπ,?_⟩
  intro u hu
  apply hsub
  change dist u a < r
  have he := unit_inner_dist_sq a u
  change 1-r^2/2<Real.cos θ at hct
  change Real.cos θ≤⟪(a:E d),(u:E d)⟫ at hu
  nlinarith [dist_nonneg (x:=u) (y:=a)]

lemma reflection_change {d} (u v : Sphere d) (x : E d) :
    ‖reflect u x-reflect v x‖≤4*‖x‖*dist u v := by
  have he : reflect u x-reflect v x =
      (2*⟪(v:E d),x⟫)•((v:E d)-(u:E d)) + (2*⟪(v:E d)-(u:E d),x⟫)•(u:E d) := by
    rw [reflect_formula,reflect_formula,inner_sub_left]
    module
  have h1 := abs_real_inner_le_norm (v:E d) x
  have h2 := abs_real_inner_le_norm ((v:E d)-(u:E d)) x
  rw [v.property,one_mul] at h1
  have hnorm : ‖(v:E d)-(u:E d)‖=dist u v := by
    change ‖(v:E d)-(u:E d)‖=dist (u:E d) (v:E d)
    rw [dist_comm,dist_eq_norm]
  calc
    _ ≤ ‖(2*⟪(v:E d),x⟫)•((v:E d)-(u:E d))‖+
        ‖(2*⟪(v:E d)-(u:E d),x⟫)•(u:E d)‖ := by rw [he]; exact norm_add_le _ _
    _ = 2*|⟪(v:E d),x⟫| * dist u v + 2*|⟪(v:E d)-(u:E d),x⟫| := by
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),hnorm,u.property,mul_one]
    _ ≤ _ := by
      rw [hnorm] at h2
      have hh := mul_le_mul_of_nonneg_right h1 (dist_nonneg : 0≤dist u v)
      nlinarith

lemma reflectBody_variation {d} {R} (hR : 1≤R) {K : Body d} (hK : Good R K) (u v : Sphere d) :
    dist (reflectBody u K) (reflectBody v K)≤4*R*dist u v := by
  change hausdorffDist (car (reflectBody u K)) (car (reflectBody v K))≤_
  rw [reflect_car,reflect_car]
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro x ⟨y,hy,rfl⟩
    refine ⟨reflect v y,⟨y,hy,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have h := reflection_change u v y
    exact h.trans (by gcongr; exact norm_bound hK hy)
  · rintro x ⟨y,hy,rfl⟩
    refine ⟨reflect u y,⟨y,hy,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    have h := reflection_change u v y
    exact h.trans (by gcongr; exact norm_bound hK hy)

end
end Steiner
