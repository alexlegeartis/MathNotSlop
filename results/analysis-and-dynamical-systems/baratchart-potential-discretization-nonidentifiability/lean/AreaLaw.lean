import Priors
import Kernel
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

lemma std_S (n : ℕ) {r : ℝ} (hr : 0<r) : StandardSurface n (S n r) :=
  Or.inl ⟨r,hr,rfl⟩
lemma std_disk (n : ℕ) (c : ℝ) {r : ℝ} (hr : 0<r) : StandardSurface n (disk n c r) :=
  Or.inr ⟨c,r,hr,rfl⟩
lemma std_A (n : ℕ) : StandardSurface n (A n) := std_disk _ _ (by norm_num)
lemma std_D (n : ℕ) : StandardSurface n (D n) := std_disk _ _ (by norm_num)
lemma area_prob {n : ℕ} (p : SurfacePrior n) {C : Set (E n)} (hC : StandardSurface n C) :
    prob (area n C) := by
  obtain ⟨h0,ht⟩ := p.mass C hC
  unfold prob area
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0.ne' ht.ne
lemma area_carried {n : ℕ} {C : Set (E n)} (hc : MeasurableSet C) :
    carried (area n C) C := by
  unfold carried area
  rw [Measure.smul_apply,Measure.restrict_apply hc.compl,Set.compl_inter_self,measure_empty,smul_zero]
lemma area_singleton {n : ℕ} (hn : 2≤n) (C : Set (E n)) (x : E n) :
    area n C {x}=0 := by
  letI : NullSingletonClass (μH[((n-1:ℕ):ℝ)] : Measure (E n)) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff (E n) (by exact_mod_cast (show 0<n-1 by omega))
  unfold area
  rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton x)]
  have he : (μH[((n-1:ℕ):ℝ)] : Measure (E n)) ({x}∩C)=0 :=
    nonpos_iff_eq_zero.mp ((measure_mono inter_subset_left).trans (by simp))
  rw [he,smul_zero]
lemma prob_finite {n : ℕ} {μ : Measure (E n)} (h : prob μ) : IsFiniteMeasure μ :=
  ⟨h ▸ ENNReal.one_lt_top⟩
lemma carried_mono {n : ℕ} {μ : Measure (E n)} {C D : Set (E n)}
    (h : carried μ C) (hCD : C⊆D) : carried μ D :=
  nonpos_iff_eq_zero.mp ((measure_mono (compl_subset_compl.mpr hCD)).trans h.le)
lemma carried_add_smul {n : ℕ} {μ ν : Measure (E n)} {C : Set (E n)}
    (hμ : carried μ C) (hν : carried ν C) (a b : ℝ≥0∞) :
    carried (a • μ+b • ν) C := by
  unfold carried at *
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,hμ,hν,smul_zero,smul_zero,add_zero]
lemma support_scale {n : ℕ} (μ : Measure (E n)) {c : ℝ≥0∞} (hc : 0<c) :
    (c•μ).support=μ.support := by
  ext x
  rw [Measure.mem_support_iff_forall,Measure.mem_support_iff_forall]
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.mul_pos_iff,hc, true_and]

lemma half_add : half+half=1 := ENNReal.inv_two_add_inv_two
lemma half_pos : 0<half := by norm_num [half]
lemma half_lt_top : half<∞ := by simp [half]
lemma half_real : half.toReal=1/2 := by norm_num [half]
lemma half_ofReal : ENNReal.ofReal (1/2)=half := by rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one]; norm_num [half,one_div]
lemma prob_halfmix {n : ℕ} {μ ν : Measure (E n)} (hμ : prob μ) (hν : prob ν) :
    prob (half•μ+half•ν) := by
  unfold prob at *
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,hμ,hν]
  simpa only [smul_eq_mul,mul_one] using half_add

lemma sigma_prob {n : ℕ} (p : SurfacePrior n) {r : ℝ} (hr : 0<r) :
    prob (sigma n r) := area_prob p (std_S n hr)
lemma rho_prob {n : ℕ} (p : SurfacePrior n) : prob (rho n) := area_prob p (std_A n)
lemma rhoD_prob {n : ℕ} (p : SurfacePrior n) : prob (rhoD n) := area_prob p (std_D n)
lemma sigma_carried (n : ℕ) (r : ℝ) : carried (sigma n r) (S n r) :=
  area_carried isClosed_sphere.measurableSet
lemma rho_carried (n : ℕ) : carried (rho n) (A n) := area_carried (A_compact n).isClosed.measurableSet
lemma rhoD_carried (n : ℕ) : carried (rhoD n) (D n) := area_carried (D_compact n).isClosed.measurableSet
lemma mu_prob {n : ℕ} (p : SurfacePrior n) {r : ℝ} (hr : 0<r) : prob (mu n r) :=
  prob_halfmix (sigma_prob p hr) (rho_prob p)
lemma mu_carried (n : ℕ) (r : ℝ) : carried (mu n r) (K n r) := by
  exact carried_add_smul (carried_mono (sigma_carried n r) subset_union_left)
    (carried_mono (rho_carried n) subset_union_right) _ _
lemma mu_support {n : ℕ} (p : SurfacePrior n) {r : ℝ} (hr : 0<r) :
    (mu n r).support=K n r := by
  rw [mu,Measure.support_add,support_scale _ half_pos,support_scale _ half_pos]
  exact congrArg₂ Set.union (p.support _ (std_S n hr)) (p.support _ (std_A n))
lemma mu_smooth {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) {r : ℝ} (hr : 0<r) (hr' : r<1/2) :
    SmoothSource n (mu n r) (K n r) := by
  refine ⟨mu_prob p hr,mu_support p hr,K_inside hn hr',?_⟩
  refine ⟨r,3/4,1/128,fun _=>1/2,fun _=>1/2,univ,univ,hr,by norm_num,rfl,sep_S_A hn hr',
    isOpen_univ,subset_univ _,contDiffOn_const,fun x hx=>by norm_num,
    isOpen_univ,subset_univ _,contDiffOn_const,fun x hx=>by norm_num,?_⟩
  rw [mu,withDensity_const,withDensity_const,half_ofReal]
  rfl

lemma pot_halfmix {n : ℕ} {μ ν : Measure (E n)} (x : E n)
    (hμ : Integrable (fun y=>ker n (x-y)) μ) (hν : Integrable (fun y=>ker n (x-y)) ν) :
    pot n (half•μ+half•ν) x=(pot n μ x+pot n ν x)/2 := by
  unfold pot
  rw [integral_add_measure (hμ.smul_measure half_lt_top.ne) (hν.smul_measure half_lt_top.ne),
    integral_smul_measure,integral_smul_measure,half_real,smul_eq_mul,smul_eq_mul]
  ring
lemma sphere_disjoint_point {n : ℕ} {x : E n} (hx : x∈S n 1) : x≠0 := by
  intro h; rw [h] at hx; simpa [S] using hx
lemma outside_of_sphere {n : ℕ} {C : Set (E n)} (hC : C⊆B n)
    {x : E n} (hx : x∈S n 1) : x∈Cᶜ := by
  intro h
  linarith [mem_B.mp (hC h),mem_S.mp hx]

lemma mu_boundary {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n)
    {r : ℝ} (hr : 0<r) (hr' : r<1/2) {x : E n} (hx : x∈S n 1) :
    pot n (mu n r) x=commonF n x := by
  have hs : compactInside (S n r) := ⟨S_compact _ _, S_inside (hr'.trans (by norm_num))⟩
  have ha : compactInside (A n) := ⟨A_compact _,A_inside hn⟩
  have his := v.exterior_integrable _ _ (sigma_prob p hr) hs (sigma_carried n r) x (outside_of_sphere hs.2 hx)
  have hia := v.exterior_integrable _ _ (rho_prob p) ha (rho_carried n) x (outside_of_sphere ha.2 hx)
  rw [mu,pot_halfmix x his hia, v.shell r hr x (by linarith [mem_S.mp hx]),commonF]
lemma eta_boundary {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n)
    {x : E n} (hx : x∈S n 1) : pot n (eta n) x=commonF n x := by
  have ha : compactInside (A n) := ⟨A_compact _,A_inside hn⟩
  have hia := v.exterior_integrable _ _ (rho_prob p) ha (rho_carried n) x (outside_of_sphere ha.2 hx)
  unfold eta
  rw [pot_halfmix x (integrable_dirac (by finiteness)) hia,commonF]
  simp [pot]
lemma eta_prob {n : ℕ} (p : SurfacePrior n) : prob (eta n) :=
  prob_halfmix (by simp [prob]) (rho_prob p)

lemma common_cont {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n) :
    ContinuousOn (commonF n) (S n 1) := by
  have hr : (0:ℝ)<3/8 := by norm_num
  have hr' : (3:ℝ)/8<1/2 := by norm_num
  have hc := K_inside hn hr'
  have H := v.exterior_cont _ _ (mu_prob p hr) hc (mu_carried n (3/8))
  have hs : S n 1⊆(K n (3/8))ᶜ := fun x hx=>outside_of_sphere hc.2 hx
  exact (H.mono hs).congr (fun x hx=>(mu_boundary hn p v hr hr' hx).symm)
lemma mu_exterior {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (v : PotentialPrior n)
    {r : ℝ} (hr : 0<r) (hr' : r<1/2) {x : E n} (hx : 1≤‖x‖) :
    pot n (mu n r) x=commonF n x := by
  have hs : compactInside (S n r) := ⟨S_compact _ _, S_inside (hr'.trans (by norm_num))⟩
  have ha : compactInside (A n) := ⟨A_compact _,A_inside hn⟩
  have his := v.exterior_integrable _ _ (sigma_prob p hr) hs (sigma_carried n r) x
    (fun h => (not_lt_of_ge hx) (mem_B.mp (hs.2 h)))
  have hia := v.exterior_integrable _ _ (rho_prob p) ha (rho_carried n) x
    (fun h => (not_lt_of_ge hx) (mem_B.mp (ha.2 h)))
  rw [mu,pot_halfmix x his hia, v.shell r hr x (by linarith),commonF]
end
end Baratchart
