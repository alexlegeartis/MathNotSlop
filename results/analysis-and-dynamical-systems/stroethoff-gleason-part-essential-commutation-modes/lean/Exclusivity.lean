import Symbols
import Conj
import Exclusive
import Mathlib.Topology.Separation.Connected
open Set Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
def E1 (F G:ℂ→ℂ) := Mode1 F G ∧ ¬Mode2 F G ∧ ¬Mode3 F G ∧ ¬IsConstant F ∧ ¬IsConstant G
def E2 (F G:ℂ→ℂ) := ¬Mode1 F G ∧ Mode2 F G ∧ ¬Mode3 F G ∧ ¬IsConstant F ∧ ¬IsConstant G
def E3 (F G:ℂ→ℂ) := ¬Mode1 F G ∧ ¬Mode2 F G ∧ Mode3 F G ∧ ¬IsConstant F ∧ ¬IsConstant G
lemma E1_congr {F G F' G':ℂ→ℂ} (e:EqOn F F' D) (f:EqOn G G' D) : E1 F G ↔ E1 F' G' :=
  and_congr (mode1_congr e f) (and_congr (not_congr (mode2_congr e f)) (and_congr
    (not_congr (mode3_congr e f)) (and_congr (not_congr (constant_congr e)) (not_congr (constant_congr f)))))
lemma E2_congr {F G F' G':ℂ→ℂ} (e:EqOn F F' D) (f:EqOn G G' D) : E2 F G ↔ E2 F' G' :=
  and_congr (not_congr (mode1_congr e f)) (and_congr (mode2_congr e f) (and_congr
    (not_congr (mode3_congr e f)) (and_congr (not_congr (constant_congr e)) (not_congr (constant_congr f)))))
lemma E3_congr {F G F' G':ℂ→ℂ} (e:EqOn F F' D) (f:EqOn G G' D) : E3 F G ↔ E3 F' G' :=
  and_congr (not_congr (mode1_congr e f)) (and_congr (not_congr (mode2_congr e f)) (and_congr
    (mode3_congr e f) (and_congr (not_congr (constant_congr e)) (not_congr (constant_congr f)))))
lemma const_analytic {F:ℂ→ℂ} (h:IsConstant F) : IsAnalytic F := by
  obtain ⟨k,hk⟩:=h
  exact (analyticOnNhd_congr D_open (fun z hz=> (hk z hz).symm)).1 (analyticOnNhd_const (v:=k))
lemma constant_coanalytic {F:ℂ→ℂ} (h:IsConstant F) : IsCoanalytic F := by
  apply const_analytic
  obtain ⟨k,hk⟩ := h
  exact ⟨conj k,fun z hz=>congrArg (starRingEnd ℂ) (hk z hz)⟩
lemma deriv_nonconst {H:ℂ→ℂ} (hn:deriv H 0≠0) : ¬IsConstant H := by
  rintro ⟨c,hc⟩
  have E : H =ᶠ[𝓝 (0:ℂ)] (fun _=>c) := by filter_upwards [D_open.mem_nhds D_zero] with z hz using hc z hz
  have HH := (hasDerivAt_const (0:ℂ) c).congr_of_eventuallyEq E
  exact hn HH.deriv
lemma inf_image {H:ℂ→ℂ} (h:ContinuousOn H D) (hn:¬IsConstant H) : (H '' D).Infinite := by
  apply ((convex_ball (0:ℂ) 1).isPreconnected.image H h).infinite_of_nontrivial
  have E : ∃ z, z∈D ∧ H z≠H 0 := by
    by_contra! hE; exact hn ⟨H 0,hE⟩
  obtain ⟨z,hz,hne⟩:=E
  exact ⟨H z,⟨z,hz,rfl⟩,H 0,⟨0,D_zero,rfl⟩,hne⟩
lemma image_conj {H:ℂ→ℂ} (h:(H '' D).Infinite) : ((fun z=>conj (H z)) '' D).Infinite := by
  rw [← Set.image_image]
  exact h.image (starRingEnd ℂ).injective.injOn
lemma add_const_analytic {H:ℂ→ℂ} (h:IsAnalytic H) (c:ℂ) : IsAnalytic (fun z=>H z+c) := by
  exact h.add analyticOnNhd_const
lemma sq_analytic {H:ℂ→ℂ} (h:IsAnalytic H) : IsAnalytic (fun z=>H z^2) := by
  change AnalyticOnNhd ℂ (fun z=>H z^2) D
  simpa only [pow_two] using (h.mul h)
lemma conj_add_coanalytic {H:ℂ→ℂ} (h:IsAnalytic H) (c:ℂ) : IsCoanalytic (fun z=>conj (H z)+c) := by
  simpa [IsCoanalytic,IsAnalytic,map_add,starRingEnd_self_apply] using add_const_analytic h (conj c)
lemma conj_sq_coanalytic {H:ℂ→ℂ} (h:IsAnalytic H) (c:ℂ) : IsCoanalytic (fun z=>(conj (H z))^2+c) := by
  simpa [IsCoanalytic,map_pow] using conj_add_coanalytic (sq_analytic h) c
lemma linear_mode {H:ℂ→ℂ} (c d:ℂ) : Mode3 (fun z=>H z+conj (H z)+c) (fun z=>H z+conj (H z)+d) := by
  exact ⟨1,-1,c-d,Or.inl one_ne_zero,fun z hz=>by ring⟩
lemma derivative_add_const {H:ℂ→ℂ} (h:DifferentiableAt ℂ H 0) (c:ℂ) :
    deriv (fun z=>H z+c) 0=deriv H 0 := by
  exact (h.hasDerivAt.add_const c).deriv
lemma no_coanalytic {H:ℂ→ℂ} (ha:IsAnalytic H) (hn:deriv H 0≠0) (c:ℂ) :
    ¬IsCoanalytic (fun z=>H z+c) := by
  intro hc
  have h := (ha 0 D_zero).differentiableAt
  have h' := (hc 0 D_zero).differentiableAt.sub_const (conj c)
  apply no_conj_diff h hn
  simpa [map_add] using! h'
lemma no_analytic_conj {H:ℂ→ℂ} (ha:IsAnalytic H) (hn:deriv H 0≠0) (c:ℂ) :
    ¬IsAnalytic (fun z=>conj (H z)+c) := by
  intro hc
  have h := (ha 0 D_zero).differentiableAt
  apply no_conj_diff h hn
  simpa using! (hc 0 D_zero).differentiableAt.sub_const c
lemma pattern1 {H:ℂ→ℂ} (ha:IsAnalytic H) (hn:deriv H 0≠0) (h0:H 0≠0) (c d:ℂ) :
    E1 (fun z=>H z+c) (fun z=>H z^2+d) := by
  have h := (ha 0 D_zero).differentiableAt
  have hs := square_ne h hn h0
  have hx : ¬IsCoanalytic (fun z=>H z+c) := no_coanalytic ha hn c
  have hy : ¬IsCoanalytic (fun z=>H z^2+d) := no_coanalytic (sq_analytic ha) hs d
  refine ⟨⟨add_const_analytic ha c,add_const_analytic (sq_analytic ha) d⟩,
    fun H=>hx H.1,?_,fun H=>hx (constant_coanalytic H),fun H=>hy (constant_coanalytic H)⟩
  rintro ⟨a,b,k,hne,he⟩
  have hi := inf_image ha.continuousOn (deriv_nonconst hn)
  have ⟨h1,h2⟩ := exclusive hi he
  exact hne.elim (fun h=>h h1) (fun h=>h h2)
lemma pattern2 {H:ℂ→ℂ} (ha:IsAnalytic H) (hn:deriv H 0≠0) (h0:H 0≠0) (c d:ℂ) :
    E2 (fun z=>conj (H z)+c) (fun z=>(conj (H z))^2+d) := by
  have h := (ha 0 D_zero).differentiableAt
  have hs := square_ne h hn h0
  have hx : ¬IsAnalytic (fun z=>conj (H z)+c) := no_analytic_conj ha hn c
  have hy : ¬IsAnalytic (fun z=>(conj (H z))^2+d) := by
    simpa [map_pow] using no_analytic_conj (sq_analytic ha) hs d
  refine ⟨fun H=>hx H.1,⟨conj_add_coanalytic ha c,conj_sq_coanalytic ha d⟩,
    ?_,fun H=>hx (const_analytic H),fun H=>hy (const_analytic H)⟩
  rintro ⟨a,b,k,hne,he⟩
  have hi := image_conj (inf_image ha.continuousOn (deriv_nonconst hn))
  have ⟨h1,h2⟩ := exclusive hi he
  exact hne.elim (fun h=>h h1) (fun h=>h h2)
lemma pattern3 {H:ℂ→ℂ} (ha:IsAnalytic H) (hn:deriv H 0≠0) (c d:ℂ) :
    E3 (fun z=>H z+conj (H z)+c) (fun z=>H z+conj (H z)+d) := by
  have h := (ha 0 D_zero).differentiableAt
  have HX := real_sum_neither h hn c
  have HY := real_sum_neither h hn d
  exact ⟨fun H=>HX.1 (H.1 0 D_zero).differentiableAt,
    fun H=>HX.2 (H.1 0 D_zero).differentiableAt,linear_mode c d,
    fun H=>HX.1 (const_analytic H 0 D_zero).differentiableAt,
    fun H=>HY.1 (const_analytic H 0 D_zero).differentiableAt⟩
end Stroethoff
