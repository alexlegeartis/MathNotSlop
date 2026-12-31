import Patch
import Frame
import JetSupport
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

/-- Every local quadratic patch satisfying the specified eigenvector and mixed
coefficient conditions produces the needed geometric arc. -/
theorem arc_from_jet {d : ℝ} (hd : 0<d) (A : WB (Full E Z) d)
    {H : Full E Z→ℝ} (hH : Represents A H)
    {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : ⟪u,v⟫_ℝ=0)
    {z : Z} (hz : ‖z‖=1)
    (ℓ : Full E Z→L[ℝ] ℝ) (B : Full E Z→L[ℝ] Full E Z→L[ℝ] ℝ)
    (hB : ∀ x y, B x y=B y x)
    (heig : ∀ w : E, ⟪u,w⟫_ℝ=0 → ⟪v,w⟫_ℝ=0 → B (embed v) (embed w)=0)
    (c κ b : ℝ) (hb : 0<b) (hmix : B (embed v) (ext z)+κ≠0)
    (hpatch : ∀ w : Full E Z, ⟪embed u,w⟫_ℝ=0 → ‖w‖≤b →
      H (embed u+w)=c+ℓ w+(1/2:ℝ)*B w w+mixQuad κ (embed v) (ext z) w) :
    Nonempty (ArcData A) := by
  let L := normalPlane u v
  let T := b/2
  have hT : 0<T := by dsimp [T]; positivity
  let D := arcDir u v
  have hD (t : ℝ) : ‖D t‖=1 := arcDir_unit hu huv t
  let U : Full E Z := embed u
  let V : Full E Z := embed v
  let W : Full E Z := ext z
  have hV : ‖V‖=1 := embed_unit hv
  have hW : ‖W‖=1 := ext_unit hz
  have hUV : ⟪U,V⟫_ℝ=0 := by change ⟪embed (Z:=Z) u,embed v⟫_ℝ=0; rwa [embed_pair]
  have hUW : ⟪U,W⟫_ℝ=0 := embed_cross_ext u z
  have hWV : ⟪W,V⟫_ℝ=0 := ext_cross_embed v z
  have hVV : ⟪V,V⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hV]; norm_num
  have hWW : ⟪W,W⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hW]; norm_num
  let p (t : ℝ) := plus A (embed (D t:E)) (embed_unit (hD t))
  have p_max (t : ℝ) : Maximizes A.K (U+t • V) (p t) := by
    have sc := congrArg (fun x : L => embed (Z:=Z) (x:E)) (baseL_scale hu huv t)
    change embed (u+t • v)=embed (‖baseL u v t‖ • (D t:E)) at sc
    rw [embed_add,embed_smul,embed_smul] at sc
    change U+t • V=‖baseL u v t‖ • embed (D t:E) at sc
    rw [sc]
    have h := plus_max hd A (embed (D t:E)) (embed_unit (hD t))
    refine ⟨h.1,?_⟩
    intro q hq
    simpa only [real_inner_smul_right] using
      mul_le_mul_of_nonneg_left (h.2 q hq) (norm_nonneg (baseL u v t))
  have coord (t : ℝ) (ht : t∈Icc 0 T) (X : Full E Z) (hX : ⟪U,X⟫_ℝ=0) :
      ⟪p t,X⟫_ℝ=ℓ X+t*(B V X+κ*⟪W,X⟫_ℝ) := by
    have ht' : 0≤t ∧ t≤b/2 := ht
    have htv : ‖t • V‖<b := by rw [norm_smul,hV,Real.norm_eq_abs,abs_of_nonneg ht'.1,mul_one]; linarith
    have hx : ∀ᶠ s : ℝ in 𝓝 0, ‖t • V+s • X‖<b := by
      have hcont : Continuous fun s : ℝ => ‖t • V+s • X‖ := by fun_prop
      exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using htv)
    apply jet_support_coordinate hH (p_max t) X _ ((1/2:ℝ)*B X X+κ*⟪V,X⟫_ℝ*⟪W,X⟫_ℝ)
    have hbase := hpatch (t • V) (by change ⟪U,t • V⟫_ℝ=0; rw [real_inner_smul_right,hUV,mul_zero]) htv.le
    change H (U+t • V)=c+ℓ (t • V)+(1/2:ℝ)*B (t • V) (t • V)+mixQuad κ V W (t • V) at hbase
    filter_upwards [hx] with s hs
    have hp := hpatch (t • V+s • X) (by change ⟪U,t • V+s • X⟫_ℝ=0; rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hUV,hX,mul_zero,mul_zero,add_zero]) hs.le
    change H (U+(t • V+s • X))=c+ℓ (t • V+s • X)+(1/2:ℝ)*B (t • V+s • X) (t • V+s • X)+mixQuad κ V W (t • V+s • X) at hp
    rw [add_assoc,hp,hbase]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,mixQuad,inner_add_right,real_inner_smul_right,hVV,hWV,hB X V]
    ring
  let P (t : ℝ) := plus (project A) (D t:E) (hD t)
  let q (t : ℝ) := plus (planeProject L (project A)) (D t) (hD t)
  let r (t : ℝ) := P t-(q t:E)
  have heP (t : ℝ) : fst (p t)=P t := project_plus hd A (D t:E) (hD t)
  have hr (t : ℝ) : r t∈Lᗮ := by
    have he := planeProject_plus hd L (project A) (D t) (hD t)
    have hh := L.sub_starProjection_mem_orthogonal (P t)
    change P t-((L.orthogonalProjectionOnto (P t):L):E)∈Lᗮ at hh
    change L.orthogonalProjectionOnto (P t)=q t at he
    rw [he] at hh
    exact hh
  have hzero : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT.le⟩
  have hrconst (t : ℝ) (ht : t∈Icc 0 T) : r t=r 0 := by
    have hh (x : E) (hx : x∈Lᗮ) : ⟪r t,x⟫_ℝ=⟪r 0,x⟫_ℝ := by
      have hux : ⟪u,x⟫_ℝ=0 := Submodule.inner_right_of_mem_orthogonal (normalPlane_u u v) hx
      have hvx : ⟪v,x⟫_ℝ=0 := Submodule.inner_right_of_mem_orthogonal (normalPlane_v u v) hx
      have hUX : ⟪U,embed (Z:=Z) x⟫_ℝ=0 := by change ⟪embed (Z:=Z) u,embed x⟫_ℝ=0; rwa [embed_pair]
      have hVX : B V (embed x)=0 := heig x hux hvx
      have hWX : ⟪W,embed x⟫_ℝ=0 := ext_cross_embed x z
      have h1 := coord t ht (embed x) hUX
      have h0 := coord 0 hzero (embed x) hUX
      rw [hVX,hWX,embed_inner,heP t] at h1
      rw [hVX,hWX,embed_inner,heP 0] at h0
      have hq1 : ⟪(q t:E),x⟫_ℝ=0 := Submodule.inner_right_of_mem_orthogonal (q t).property hx
      have hq0 : ⟪(q 0:E),x⟫_ℝ=0 := Submodule.inner_right_of_mem_orthogonal (q 0).property hx
      dsimp [r]
      rw [inner_sub_left,inner_sub_left,hq1,hq0,h1,h0]
      ring
    let x := r t-r 0
    have hx : x∈Lᗮ := Submodule.sub_mem _ (hr t) (hr 0)
    have he := hh x hx
    have hf : ⟪x,x⟫_ℝ=0 := by dsimp [x] at he ⊢; rw [inner_sub_left,he,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hf)
  refine ⟨⟨L,normalPlane_dim hu hv huv,0,T,hT,D,arcDir_cont hu huv,hD,r 0,?_,?_⟩⟩
  · intro t ht
    have he := hrconst t ht
    change P t=(q t:E)+r 0
    rw [←he]
    dsimp [r]
    abel
  · change snd (p 0)≠snd (p T)
    intro he
    have h1 := coord 0 hzero W hUW
    have h2 := coord T (right_mem_Icc.mpr hT.le) W hUW
    rw [ext_inner,he,←ext_inner] at h1
    rw [hWW] at h1 h2
    have hne : B V W+κ≠0 := hmix
    exact hne ((mul_eq_zero.mp (show T*(B V W+κ)=0 by linarith)).resolve_left hT.ne')
end Baz
