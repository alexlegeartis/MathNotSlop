import Geometry
import Acute
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.ProperSpace

open Set Metric Filter
open scoped RealInnerProductSpace Topology
namespace Covariogram
noncomputable section

theorem carrier_compact {d : ℕ} (K : Body d) : IsCompact (carrier K) := K.val.isCompact

theorem carrier_nonempty {d : ℕ} (K : Body d) : (carrier K).Nonempty := K.val.nonempty

theorem exists_contact {d : ℕ} (K : Body d) (u : E d) :
    ∃ p∈carrier K,∀ q∈carrier K,⟪u,q⟫≤⟪u,p⟫ := by
  obtain ⟨p,hp,hmax⟩ := (carrier_compact K).exists_isMaxOn (carrier_nonempty K)
    (show ContinuousOn (fun x : E d=>⟪u,x⟫) (carrier K) from by fun_prop)
  exact ⟨p,hp,fun q hq=>hmax hq⟩

def contact {d : ℕ} (K : Body d) (u : E d) := Classical.choose (exists_contact K u)

def support {d : ℕ} (K : Body d) (u : E d) : ℝ := ⟪u,contact K u⟫

theorem contact_mem {d : ℕ} (K : Body d) (u : E d) : contact K u∈carrier K :=
  (Classical.choose_spec (exists_contact K u)).1

theorem support_le {d : ℕ} (K : Body d) (u : E d) (p : E d) (hp : p∈carrier K) :
    ⟪u,p⟫≤support K u := (Classical.choose_spec (exists_contact K u)).2 p hp

def Smooth {d : ℕ} (K : Body d) : Prop :=
  ∀ p∈carrier K,∀ u v : E d, ‖u‖=1→‖v‖=1→
    ⟪u,p⟫=support K u→⟪v,p⟫=support K v→u=v

def UnitSphere (d : ℕ) := {u : E d // ‖u‖=1}

instance {d : ℕ} : MetricSpace (UnitSphere d) := inferInstanceAs (MetricSpace {u : E d // ‖u‖=1})

instance {d : ℕ} : CompactSpace (UnitSphere d) := by
  have hh : {u : E d|‖u‖=1}=sphere (0:E d) 1 := by ext u; simp [mem_sphere,dist_zero_right]
  unfold UnitSphere
  exact isCompact_iff_compactSpace.mp (show IsCompact {u : E d|‖u‖=1} from hh.symm ▸ isCompact_sphere _ _)

def Net {d n : ℕ} (u : Fin n→E d) (η : ℝ) : Prop :=
  (∀ i,‖u i‖=1) ∧ (∀ v : E d,‖v‖=1→∃ i,‖v-u i‖<η) ∧
  PairSeparate (forms u) ∧ TripleSeparate (forms u)

theorem radius_exists {d : ℕ} (L : Body d) : ∃ R : ℝ,0<R∧∀ x∈carrier L,‖x‖≤R := by
  obtain ⟨r,hr⟩ := (carrier_compact L).isBounded.subset_closedBall (0:E d)
  exact ⟨max 1 r,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x hx => (by simpa [mem_closedBall,dist_zero_right] using hr hx : ‖x‖≤r).trans (le_max_right _ _)⟩

theorem support_bound {d : ℕ} (K : Body d) {R : ℝ}
    (hR : ∀ x∈carrier K,‖x‖≤R) (u : E d) (hu : ‖u‖=1) : support K u≤R := by
  unfold support
  exact (real_inner_le_norm _ _).trans (by simpa [hu] using hR _ (contact_mem K u))

theorem support_diff {d : ℕ} (K : Body d) {R : ℝ}
    (hR : ∀ x∈carrier K,‖x‖≤R) (u v : E d) :
    support K u-support K v≤‖u-v‖*R := by
  have h := support_le K v (contact K u) (contact_mem K u)
  have h' := (real_inner_le_norm (u-v) (contact K u)).trans
    (mul_le_mul_of_nonneg_left (hR _ (contact_mem K u)) (norm_nonneg _))
  rw [inner_sub_left] at h'
  unfold support at *
  linarith

theorem continuous_support {d : ℕ} (K : Body d) : Continuous (support K) := by
  obtain ⟨R,hR,hr⟩ := radius_exists K
  refine LipschitzWith.continuous (K:=⟨R,hR.le⟩) ?_
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (support K u) (support K v)≤R*dist u v
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  have h1 := support_diff K hr u v
  have h2 := support_diff K hr v u
  rw [norm_sub_rev v u] at h2
  constructor <;> nlinarith

theorem normalized {d : ℕ} (x : E d) (hx : x≠0) :
    ‖‖x‖⁻¹•x‖=1 ∧ ⟪‖x‖⁻¹•x,x⟫=‖x‖ := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
    <;> ring

theorem circ_contains {d n : ℕ} (L : Body d) (u : Fin n→E d) :
    carrier L ⊆ Offsets u (fun i=>support L (u i)) := by
  intro x hx i
  exact support_le L (u i) x hx

theorem circ_bounded {d n : ℕ} (L : Body d) (u : Fin n→E d) {η R : ℝ}
    (hη : η≤1/2) (hR : 0<R) (hr : ∀ x∈carrier L,‖x‖≤R) (net : Net u η) :
    ∀ x∈Offsets u (fun i=>support L (u i)),‖x‖≤2*R := by
  intro x hx
  by_cases hx0 : x=0
  · simp [hx0,hR.le]
  let w := ‖x‖⁻¹•x
  have hw : ‖w‖=1 ∧ ⟪w,x⟫=‖x‖ := normalized x hx0
  obtain ⟨i,hi⟩ := net.2.1 w hw.1
  have hi' := support_bound L hr (u i) (net.1 i)
  have h := real_inner_le_norm (w-u i) x
  rw [inner_sub_left,hw.2] at h
  have hh := mul_le_mul_of_nonneg_right (hi.le.trans hη) (norm_nonneg x)
  have hx' := hx i
  change ⟪u i,x⟫≤support L (u i) at hx'
  linarith

theorem circ_slack {d n : ℕ} (L : Body d) (u : Fin n→E d) {η R : ℝ}
    (hη : 0<η) (hη' : η≤1/2) (hR : 0<R) (hr : ∀ x∈carrier L,‖x‖≤R) (net : Net u η)
    (x : E d) (hx : x∈Offsets u (fun i=>support L (u i))) (w : E d) (hw : ‖w‖=1) :
    ⟪w,x⟫≤support L w+3*R*η := by
  obtain ⟨i,hi⟩ := net.2.1 w hw
  have hnorm := circ_bounded L u hη' hR hr net x hx
  have h1 := real_inner_le_norm (w-u i) x
  rw [inner_sub_left] at h1
  have h2 := support_diff L hr (u i) w
  rw [norm_sub_rev (u i) w] at h2
  have h3 := mul_le_mul_of_nonneg_right hi.le (norm_nonneg x)
  have h4 := mul_le_mul_of_nonneg_left hnorm hη.le
  have h5 := mul_le_mul_of_nonneg_right hi.le hR.le
  have hx' := hx i
  change ⟪u i,x⟫≤support L (u i) at hx'
  linarith

/-- A point satisfying the support inequalities with error δ lies within
δ of the body, directly from the Hilbert projection theorem. -/
theorem point_close {d : ℕ} (L : Body d) {x : E d} {δ : ℝ} (hδ : 0≤δ)
    (h : ∀ w : E d, ‖w‖=1→⟪w,x⟫≤support L w+δ) :
    ∃ y∈carrier L,dist x y≤δ := by
  obtain ⟨y,hy,hmin⟩ := exists_norm_eq_iInf_of_complete_convex (carrier_nonempty L)
    (carrier_compact L).isComplete L.val.convex x
  by_cases hxy : x=y
  · exact ⟨y,hy,by simp [hxy,hδ]⟩
  let w := ‖x-y‖⁻¹•(x-y)
  have hn := normalized (x-y) (sub_ne_zero.mpr hxy)
  have hsup : support L w=⟪w,y⟫ := by
    apply le_antisymm _ (support_le L w y hy)
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero L.val.convex hy).mp hmin
    have hh := hproj (contact L w) (contact_mem L w)
    have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg (x-y))) hh
    change ⟪w,contact L w⟫≤⟪w,y⟫
    have he : ⟪w,contact L w-y⟫≤0 := by
      unfold w
      rw [real_inner_smul_left]
      exact hmul
    rw [inner_sub_right] at he
    linarith
  have hx := h w hn.1
  rw [hsup] at hx
  have hh : ⟪w,x⟫-⟪w,y⟫=‖x-y‖ := by
    rw [← inner_sub_right]
    exact hn.2
  exact ⟨y,hy,by rw [dist_eq_norm]; linarith⟩

/-- Build the actual finite circumscription, not an abstract polytope
existence hypothesis. All selected directions are actual facets because
the contact of a smooth body admits a unique unit normal. -/
theorem circumscribe {d n : ℕ} (L : Body d) (hs : Smooth L) (u : Fin n→E d)
    {η R : ℝ} (hη : η≤1/2) (hR : 0<R) (hr : ∀ x∈carrier L,‖x‖≤R)
    (net : Net u η) :
    ∃ (K : Body d) (P : PolyData K n),
      P.u=u ∧ P.h=(fun i=>support L (u i)) := by
  let S := Offsets u (fun i=>support L (u i))
  have hs_closed : IsClosed S := by
    change IsClosed {x|∀ i,⟪u i,x⟫≤support L (u i)}
    rw [show {x : E d|∀ i,⟪u i,x⟫≤support L (u i)}=⋂ i,{x : E d|⟪u i,x⟫≤support L (u i)} by ext; simp]
    apply isClosed_iInter
    intro i
    exact isClosed_le (by fun_prop) continuous_const
  have hs_convex : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    intro i
    change ⟪u i,a•x+b•y⟫≤ support L (u i)
    simp only [inner_add_right,real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy i) hb
    change a*⟪u i,x⟫≤a*support L (u i) at h1
    change b*⟪u i,y⟫≤b*support L (u i) at h2
    calc _ ≤ a*support L (u i)+b*support L (u i) := add_le_add h1 h2
         _ = _ := by rw [← add_mul,hab,one_mul]
  have hs_compact : IsCompact S := (isCompact_closedBall (0:E d) (2*R)).of_isClosed_subset hs_closed
    (fun x hx=>by simpa [mem_closedBall,dist_zero_right] using circ_bounded L u hη hR hr net x hx)
  have hsub : carrier L⊆S := circ_contains L u
  let K : Body d := ⟨⟨S,hs_convex,hs_compact,(carrier_nonempty L).mono hsub⟩,
    L.property.mono (interior_mono hsub)⟩
  have hinj : Function.Injective u := by
    intro i j h
    by_contra hij
    obtain ⟨x,hx,hx'⟩ := net.2.2.1.2 i j hij
    simp only [forms_apply,h] at hx
    exact hx' hx
  let P : PolyData K n :=
    ⟨u,fun i=>support L (u i),net.1,hinj,rfl,fun i=>⟨contact L (u i),rfl,
      fun j hj=>by
        have h := support_le L (u j) (contact L (u i)) (contact_mem L (u i))
        apply lt_of_le_of_ne h
        intro he
        exact hj (hinj (hs _ (contact_mem L (u i)) _ _ (net.1 j) (net.1 i) he rfl))⟩⟩
  exact ⟨K,P,rfl,rfl⟩

theorem uniform_unit_acute {d : ℕ} (L : Body d) (hs : Smooth L) :
    ∃ δ : ℝ,0<δ ∧ ∀ x∈cthickening δ (carrier L),∀ u v : E d,
      ‖u‖=1→‖v‖=1→⟪u,x⟫=support L u→⟪v,x⟫=support L v→0<⟪u,v⟫ := by
  let touch : E d→UnitSphere d→Prop := fun x u=>⟪u.val,x⟫=support L u.val
  have ht : IsClosed {z : E d × UnitSphere d|touch z.1 z.2} := by
    exact isClosed_eq (by fun_prop) ((continuous_support L).comp (continuous_subtype_val.comp continuous_snd))
  have hunique : ∀ p∈carrier L,∀ u v : UnitSphere d,touch p u→touch p v→u=v :=
    fun p hp u v hu hv=>Subtype.ext (hs p hp u.val v.val u.property v.property hu hv)
  let dot : UnitSphere d→UnitSphere d→ℝ := fun u v=>⟪u.val,v.val⟫
  have hd : Continuous (fun z : UnitSphere d × UnitSphere d=>dot z.1 z.2) := by unfold dot; fun_prop
  have hpos : ∀ u : UnitSphere d,0<dot u u := by
    intro u
    unfold dot
    rw [real_inner_self_eq_norm_sq,u.property]
    norm_num
  obtain ⟨δ,hδ,ha⟩ := uniform_acute (carrier_compact L) touch ht hunique dot hd hpos
  exact ⟨δ,hδ,fun x hx u v hu hv h1 h2=>ha x hx ⟨u,hu⟩ ⟨v,hv⟩ h1 h2⟩

/-- Classical input: smooth full-dimensional convex bodies are dense.
The arbitrarily fine generic nets are proved separately. The actual
circumscribed good polytopes are constructed above and below. -/
theorem dense_good {d : ℕ} (smooth_dense : Dense {L : Body d|Smooth L})
    (nets : ∀ η : ℝ,0<η→∃ (n : ℕ) (u : Fin n→E d),Net u η) :
    Dense {K : Body d|Good K} := by
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨L,hL,hKL⟩ := smooth_dense.exists_dist_lt K (half_pos hε)
  obtain ⟨R,hR,hr⟩ := radius_exists L
  obtain ⟨δ,hδ,ha⟩ := uniform_unit_acute L hL
  let η := min (1/2) (min (δ/(3*R)) (ε/(12*R)))
  have he : 0<η := by unfold η; positivity
  have he1 : η≤1/2 := min_le_left _ _
  have he2 : 3*R*η≤δ := by
    have hh : η≤δ/(3*R) := (min_le_right _ _).trans (min_le_left _ _)
    have H := (le_div_iff₀ (by positivity : 0<3*R)).mp hh
    linarith
  have he3 : 3*R*η<ε/2 := by
    have hh : η≤ε/(12*R) := (min_le_right _ _).trans (min_le_right _ _)
    have H := (le_div_iff₀ (by positivity : 0<12*R)).mp hh
    nlinarith
  obtain ⟨n,u,net⟩ := nets η he
  obtain ⟨P,Q,hQu,hQh⟩ := circumscribe L hL u he1 hR hr net
  have hcar : carrier P=Offsets u (fun i=>support L (u i)) := by rw [Q.halfspaces,hQu,hQh]
  have hpoint : ∀ x∈carrier P,∃ y∈carrier L,dist x y≤3*R*η := by
    intro x hx
    rw [hcar] at hx
    exact point_close L (by positivity) (circ_slack L u he he1 hR hr net x hx)
  have hPL : dist P L≤3*R*η := by
    change hausdorffDist (carrier P) (carrier L)≤_
    apply hausdorffDist_le_of_mem_dist (by positivity) hpoint
    intro x hx
    exact ⟨x,by rw [hcar]; exact circ_contains L u hx,by simp; positivity⟩
  have hgood : GoodPoly Q := by
    refine ⟨by rw [hQu]; exact net.2.2.1,by rw [hQu]; exact net.2.2.2,?_⟩
    intro i j h
    obtain ⟨x,hxi,hxj,hother⟩ := h.2
    have hx : x∈carrier P := by
      rw [Q.halfspaces]
      intro k
      by_cases hki : k=i
      · subst k; exact hxi.le
      by_cases hkj : k=j
      · subst k; exact hxj.le
      exact (hother k hki hkj).le
    obtain ⟨y,hy,hd⟩ := hpoint x hx
    have hthick := mem_cthickening_of_dist_le x y δ (carrier L) hy (hd.trans he2)
    apply ha x hthick _ _ (Q.unit i) (Q.unit j)
    · rw [hQu,hQh] at hxi
      simpa [hQu] using hxi
    · rw [hQu,hQh] at hxj
      simpa [hQu] using hxj
  refine ⟨P,?_,⟨n,Q,hgood⟩⟩
  change dist P K<ε
  rw [dist_comm P K]
  exact (dist_triangle K L P).trans_lt (by rw [dist_comm L P]; linarith)
end
end Covariogram
