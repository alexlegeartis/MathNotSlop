import Fubini
import Osc
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

instance sphereCompact (d : ℕ) : CompactSpace (Sphere d) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {u : E d | ‖u‖=1}
  have he : {u : E d | ‖u‖=1} = sphere (0:E d) 1 := by ext u; exact (mem_sphere_zero_iff_norm).symm
  rw [he]; exact isCompact_sphere _ _

def cap {d : ℕ} (a : Sphere d) (θ : ℝ) : Set (Sphere d) :=
  {u | Real.cos θ≤⟪(a:E d),(u:E d)⟫}
lemma cap_compact {d} (a : Sphere d) (θ : ℝ) : IsCompact (cap a θ) :=
  (isClosed_le continuous_const (by fun_prop : Continuous (fun u : Sphere d => ⟪(a:E d),(u:E d)⟫))).isCompact
lemma center_mem_cap {d} (a : Sphere d) (θ : ℝ) : a∈cap a θ := by
  unfold cap
  simpa [a.property] using Real.cos_le_one θ

lemma support_continuous {d} {R} (hR : 1≤R) {K : Body d} (hK : Good R K) :
    Continuous (support K : Sphere d → ℝ) := by
  have h : LipschitzWith ⟨R,by linarith⟩ (support K : Sphere d → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change dist (support K u) (support K v) ≤ R*dist u v
    simpa [Real.dist_eq] using support_lipschitz hK u v
  exact h.continuous
lemma ball_interior {d} {r : ℝ} (hr : 0<r) : (interior (car (ballBody d r hr.le))).Nonempty := by
  rw [car_ball]
  exact ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)⟩

lemma support_bracket {d} (hd : 0<d) (prior : CDSupport d) {R} (hR : 1≤R)
    {K : Body d} (hK : Good R K) (a : Sphere d) :
    (∃ x : Sphere d, support K x ≤ 1) ∧ (∃ y : Sphere d, 1 ≤ support K y) := by
  have hn : (univ : Set (Sphere d)).Nonempty := ⟨a,mem_univ _⟩
  have hc : ContinuousOn (support K) (univ : Set (Sphere d)) := (support_continuous hR hK).continuousOn
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn hn hc
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn hn hc
  refine ⟨⟨x,?_⟩,⟨y,?_⟩⟩
  · by_contra! h
    let r := support K x
    have hr : 0<r := by dsimp [r]; linarith
    have hsub := prior.subset_of_le (ballBody d r hr.le) K (ball_interior hr) hK.2.2
      (fun u => by rw [support_ball]; exact hx (mem_univ u))
    have hV := measureReal_mono hsub (finite_car K)
    change vol (closedBall (0:E d) r)≤vol (car K) at hV
    rw [ball_vol _ hr.le,hK.2.1] at hV
    have hp : (1:ℝ)<r^d := one_lt_pow₀ (by exact h) hd.ne'
    nlinarith [mul_lt_mul_of_pos_right hp (κ_pos d)]
  · by_contra! h
    let r := max (1/2:ℝ) (support K y)
    have hr : 0<r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r<1 := max_lt (by norm_num) h
    have hsub := prior.subset_of_le K (ballBody d r hr.le) hK.2.2 (ball_interior hr)
      (fun u => by rw [support_ball]; exact (hy (mem_univ u)).trans (le_max_right _ _))
    have hV := measureReal_mono hsub (finite_car (ballBody d r hr.le))
    change vol (car K)≤vol (closedBall (0:E d) r) at hV
    rw [ball_vol _ hr.le,hK.2.1] at hV
    have hp : r^d < (1:ℝ) := pow_lt_one₀ hr.le hr1 hd.ne'
    nlinarith [mul_lt_mul_of_pos_right hp (κ_pos d)]

def reflectSphere {d : ℕ} (u v : Sphere d) : Sphere d := ⟨reflect u v,((reflect u).norm_map _).trans v.property⟩

lemma support_reflect_bound {d} (prior : CDSupport d) {R} {K : Body d} (hK : Good R K)
    (u v : Sphere d) : |support K (reflectSphere u v)-support K v|≤dist K (reflectBody u K) := by
  rw [show support K (reflectSphere u v) = support (reflectBody u K) v from (support_reflect K u v).symm,abs_sub_comm]
  exact (prior.dist_bound K (reflectBody u K) hK.2.2 (reflect_good u hK).2.2 _ dist_nonneg).1 le_rfl v

/-- Bounded orbit transport from cap center suffices; no full SO(d) generation is needed. -/
theorem cap_good {d} (hd : 0<d) (prior : CDSupport d) {R} (hR : 1≤R)
    {K : Body d} (hK : Good R K) (a : Sphere d) {θ : ℝ} (hθ : θ≤Real.pi)
    {m : ℕ} (hm : 0<m) (hmθ : Real.pi≤2*(m:ℝ)*θ) (hδ : 0<dist K (B d)) :
    ∃ u∈cap a θ, dist K (B d)/(8*(m:ℝ)) ≤ dist K (reflectBody u K) := by
  let D := dist K (B d)/(8*(m:ℝ))
  have hD : 0≤D := by dsimp [D]; positivity
  by_contra! hh
  let f : E d → ℝ := fun x => if h : ‖x‖=1 then support K ⟨x,h⟩ else 0
  have hdiff : ∀ u : Sphere d, u∈cap a θ → ∀ y : E d, ‖y‖=1 →
      dist (f (reflect u y)) (f y)≤D := by
    intro u hu y hy
    have hz : ‖reflect u y‖=1 := ((reflect u).norm_map _).trans hy
    simp only [f,dif_pos hz,dif_pos hy,Real.dist_eq]
    exact (support_reflect_bound prior hK u ⟨y,hy⟩).trans (hh u hu).le
  have hosc (x : Sphere d) : |support K x-support K a|≤2*(m:ℝ)*D := by
    have h := cap_osc a x f hθ hD hm hmθ hdiff
    simpa only [Real.dist_eq,f,dif_pos x.property,dif_pos a.property] using h
  have hspan (x y : Sphere d) : |support K x-support K y|≤4*(m:ℝ)*D := by
    calc
      _ = |(support K x-support K a)+(support K a-support K y)| := by congr 1; ring
      _ ≤ |support K x-support K a|+|support K a-support K y| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm (support K a)]; linarith [hosc x,hosc y]
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := support_bracket hd prior hR hK a
  have hbound (u : Sphere d) : |support K u-support (B d) u|≤4*(m:ℝ)*D := by
    rw [support_B,abs_le]
    constructor
    · linarith [(abs_le.mp (hspan y u)).2]
    · linarith [(abs_le.mp (hspan u x)).2]
  have h := (prior.dist_bound K (B d) hK.2.2 (κ_B_good hR).2.2 _ (by positivity)).2 hbound
  have he : 4*(m:ℝ)*D = dist K (B d)/2 := by dsimp [D]; field_simp; ring
  rw [he] at h
  linarith

end
end Steiner
