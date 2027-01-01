import PowerRate
open Set Metric MeasureTheory WithLp Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology Pointwise
namespace Steiner
noncomputable section

def CenteredRel {d : ℕ} (hd : 0<d) (u : Sphere d) (K L : Body d) : Prop :=
  ∀ z : Cross d, (fibers hd u K z=∅ ∧ fibers hd u L z=∅) ∨
    ∃ l m : ℝ, 0≤l ∧ fibers hd u K z=segment l m ∧ fibers hd u L z=segment l 0

lemma segment_nonempty {l m : ℝ} (hl : 0≤l) : (segment l m).Nonempty :=
  ⟨m,by unfold segment; constructor <;> linarith⟩

lemma centered_unique {d} (hd : 0<d) (u : Sphere d) (K L₁ L₂ : Body d)
    (h1 : CenteredRel hd u K L₁) (h2 : CenteredRel hd u K L₂) : L₁=L₂ := by
  have he (z : Cross d) : fibers hd u L₁ z=fibers hd u L₂ z := by
    rcases h1 z with ⟨h0,hL₁⟩|⟨l₁,m₁,hl₁,hK₁,hL₁⟩ <;>
      rcases h2 z with ⟨h0',hL₂⟩|⟨l₂,m₂,hl₂,hK₂,hL₂⟩
    · rw [hL₁,hL₂]
    · exfalso
      rw [h0] at hK₂
      exact (segment_nonempty (m:=m₂) hl₂).ne_empty hK₂.symm
    · exfalso
      rw [h0'] at hK₁
      exact (segment_nonempty (m:=m₁) hl₁).ne_empty hK₁.symm
    · rw [hK₁] at hK₂
      have hh := congrArg (fun A : Set ℝ=>volume.real A) hK₂
      rw [segment_len hl₁,segment_len hl₂] at hh
      rw [hL₁,hL₂,hh]
  apply ConvexBody.ext
  change car L₁=car L₂
  ext x
  obtain ⟨⟨z,t⟩,rfl⟩ := (coord hd u).surjective x
  change t ∈ fibers hd u L₁ z ↔ t ∈ fibers hd u L₂ z
  rw [he]

lemma steiner_map_unique {d} {hd : 0<d} {R} (S T : SteinerOp hd R) (u : Sphere d) (K : State d R) :
    S.map (u,K)=T.map (u,K) :=
  Subtype.ext (centered_unique hd u K.val _ _ (S.centered u K) (T.centered u K))

lemma car_smul {d} (r : ℝ) (K : Body d) : car (r•K)=r•car K := rfl
lemma scale_volume {d} (K : Body d) {r : ℝ} (hr : 0≤r) :
    vol (car (r•K)) = r^d*vol (car K) := by
  rw [car_smul,vol,Measure.real,Measure.addHaar_smul_of_nonneg volume hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _),finrank_euclideanSpace_fin]
  rfl
lemma scale_interior {d} {K : Body d} (hK : (interior (car K)).Nonempty) {r : ℝ} (hr : r≠0) :
    (interior (car (r•K))).Nonempty := by
  rw [car_smul]
  change (interior ((Homeomorph.smulOfNeZero r hr) '' car K)).Nonempty
  rw [← (Homeomorph.smulOfNeZero r hr).image_interior]
  exact hK.image _
lemma scale_support {d} (K : Body d) {r : ℝ} (hr : 0≤r) (u : Sphere d) :
    support (r•K) u=r*support K u := by
  obtain ⟨x,hx,hxE,hxM⟩ := support_attains K u
  obtain ⟨y,hy,hyE,hyM⟩ := support_attains (r•K) u
  rw [car_smul] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  have hh : r•x∈car (r•K) := by rw [car_smul]; exact ⟨x,hx,rfl⟩
  have h1 := hyM _ hh
  rw [real_inner_smul_right,← hxE] at h1
  have h2 := mul_le_mul_of_nonneg_left (hxM z hz) hr
  rw [← real_inner_smul_right,← hyE] at h2
  exact le_antisymm h2 h1

theorem scale_dist {d} (prior : CDSupport d) {K L : Body d}
    (hK : (interior (car K)).Nonempty) (hL : (interior (car L)).Nonempty) {r : ℝ} (hr : 0<r) :
    dist (r•K) (r•L)=r*dist K L := by
  have hKr := scale_interior hK hr.ne'
  have hLr := scale_interior hL hr.ne'
  have h1 := (prior.dist_bound (r•K) (r•L) hKr hLr _ (mul_nonneg hr.le dist_nonneg)).2
    (fun u=>by
      rw [scale_support K hr.le,scale_support L hr.le,← mul_sub,abs_mul,abs_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left ((prior.dist_bound K L hK hL _ dist_nonneg).1 le_rfl u) hr.le)
  have h2 := (prior.dist_bound K L hK hL _ (div_nonneg dist_nonneg hr.le)).2
    (fun u=>by
      apply (le_div_iff₀ hr).2
      have h := (prior.dist_bound (r•K) (r•L) hKr hLr _ dist_nonneg).1 le_rfl u
      rw [scale_support K hr.le,scale_support L hr.le,← mul_sub,abs_mul,abs_of_nonneg hr.le,mul_comm r] at h
      exact h)
  exact le_antisymm h1 (by simpa [mul_comm] using (le_div_iff₀ hr).1 h2)

lemma coord_scale {d} (hd : 0<d) (u : Sphere d) (r : ℝ) (z : Cross d) (t : ℝ) :
    coord hd u (r•z,r*t)=r•coord hd u (z,t) := by
  rw [coord_apply,coord_apply,← map_smul]
  rfl

lemma fibers_scale {d} (hd : 0<d) (u : Sphere d) (K : Body d) {r : ℝ} (hr : 0<r) (z : Cross d) :
    fibers hd u (r•K) (r•z)=r•fibers hd u K z := by
  ext t
  change coord hd u (r•z,t)∈car (r•K) ↔ t∈r•fibers hd u K z
  rw [car_smul]
  constructor
  · intro ht
    let s := t/r
    have hs : r*s=t := by dsimp [s]; field_simp
    rw [← hs,coord_scale] at ht
    obtain ⟨x,hx,hxE⟩ := ht
    have hxe : x=coord hd u (z,s) := by
      exact (smul_right_injective (E d) hr.ne') hxE
    refine ⟨s,?_ ,?_⟩
    · change coord hd u (z,s) ∈ car K
      rwa [← hxe]
    · exact hs
  · rintro ⟨s,hs,rfl⟩
    change coord hd u (r•z,r*s)∈r•car K
    rw [coord_scale]
    exact ⟨_,hs,rfl⟩

lemma segment_scale (l m : ℝ) {r : ℝ} (hr : 0<r) :
    r•segment l m=segment (r*l) (r*m) := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    change r*s∈Icc (r*m-r*l/2) (r*m+r*l/2)
    change m-l/2≤s ∧ s≤m+l/2 at hs
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hs.1 hr.le],
      by nlinarith [mul_le_mul_of_nonneg_left hs.2 hr.le]⟩
  · intro ht
    change r*m-r*l/2≤t ∧ t≤r*m+r*l/2 at ht
    refine ⟨t/r,?_,?_⟩
    · change m-l/2≤t/r ∧ t/r≤m+l/2
      constructor
      · exact (le_div_iff₀ hr).2 (by nlinarith [ht.1])
      · exact (div_le_iff₀ hr).2 (by nlinarith [ht.2])
    · change r*(t/r)=t
      field_simp

theorem centered_scale {d} {hd : 0<d} {u : Sphere d} {K L : Body d}
    (h : CenteredRel hd u K L) {r : ℝ} (hr : 0<r) : CenteredRel hd u (r•K) (r•L) := by
  intro z'
  let z := r⁻¹•z'
  have hz : r•z=z' := by dsimp [z]; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [← hz,fibers_scale hd u K hr,fibers_scale hd u L hr]
  rcases h z with ⟨he,hf⟩|⟨l,m,hl,he,hf⟩
  · rw [he,hf]; simp
  · rw [he,hf,segment_scale _ _ hr,segment_scale _ _ hr,mul_zero]
    exact Or.inr ⟨r*l,r*m,mul_nonneg hr.le hl,rfl,rfl⟩

/-- Every full-dimensional convex body can be placed in the exact normalized
state space by a positive scaling about the origin. -/
theorem normalize_body {d} (hd : 0<d) (K : Body d) (hK : (interior (car K)).Nonempty) :
    ∃ r R : ℝ, 0<r ∧ 1≤R ∧ Good R (r•K) := by
  have hv : 0<vol (car K) := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume hK).ne' (finite_car K)
  let r := (κ d/vol (car K))^((d:ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos (div_pos (κ_pos d) hv) _
  have hres : r^d=κ d/vol (car K) :=
    Real.rpow_inv_natCast_pow (div_nonneg (κ_pos d).le hv.le) hd.ne'
  obtain ⟨R0,hR0,hKb⟩ := (r•K).isBounded.exists_pos_norm_le
  let R := max 1 R0
  have hR : 1≤R := le_max_left _ _
  refine ⟨r,R,hr,hR,?_⟩
  refine ⟨?_,?_,scale_interior hK hr.ne'⟩
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hKb _ hx).trans (le_max_right _ _)
  · rw [scale_volume K hr.le,hres,div_mul_cancel₀ _ hv.ne']

theorem scaled_trajectory {d} {R} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ→Ω→Sphere d) {r : ℝ} (hr : 0<r) (n : ℕ) (ω : Ω) :
    CenteredRel hd (U n ω) (r•(traj S K0 U n ω).val) (r•(traj S K0 U (n+1) ω).val) := by
  rw [traj_succ]
  exact centered_scale (S.centered (U n ω) (traj S K0 U n ω)) hr

end
end Steiner
