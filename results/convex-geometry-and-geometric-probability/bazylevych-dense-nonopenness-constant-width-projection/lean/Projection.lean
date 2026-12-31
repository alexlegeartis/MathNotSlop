import Fiber
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

abbrev Full (E Z : Type*) := WithLp 2 (E × Z)
abbrev fst : Full E Z → E := WithLp.fst
abbrev snd : Full E Z → Z := WithLp.snd

def embed (u : E) : Full E Z := WithLp.toLp 2 (u,0)

@[simp] lemma embed_fst (u : E) : fst (embed (Z:=Z) u)=u := rfl
@[simp] lemma embed_snd (u : E) : snd (embed (Z:=Z) u)=0 := rfl

lemma pyth (x y : Full E Z) : dist x y ^ 2 = dist (fst x) (fst y)^2 + dist (snd x) (snd y)^2 := by
  simp only [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,WithLp.sub_snd]

lemma fst_dist_le (x y : Full E Z) : dist (fst x) (fst y) ≤ dist x y := by
  by_contra! h
  have hh := pyth x y
  have hlt := pow_lt_pow_left₀ h dist_nonneg (by decide : 2≠0)
  nlinarith [sq_nonneg (dist (snd x) (snd y))]

lemma snd_dist_le (x y : Full E Z) : dist (snd x) (snd y) ≤ dist x y := by
  by_contra! h
  have hh := pyth x y
  have hlt := pow_lt_pow_left₀ h dist_nonneg (by decide : 2≠0)
  nlinarith [sq_nonneg (dist (fst x) (fst y))]

lemma embed_unit {u : E} (hu : ‖u‖=1) : ‖embed (Z:=Z) u‖=1 := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [embed,hu]

lemma embed_inner (x : Full E Z) (u : E) : ⟪x,embed u⟫_ℝ=⟪fst x,u⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp [embed]

/-- The actual orthogonal projection (first coordinate of the Euclidean product). -/
def project {d : ℝ} (A : WB (Full E Z) d) : WB E d where
  K := fst '' A.K
  compact := A.compact.image (WithLp.continuous_fst 2 E Z)
  nonempty := A.nonempty.image _
  convex := A.convex.linear_image (WithLp.fstL 2 ℝ E Z).toLinearMap
  bound := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (fst_dist_le x y).trans (A.bound x hx y hy)
  antipodal := by
    intro u hu
    obtain ⟨x,hx,y,hy,he⟩ := A.antipodal (embed (Z:=Z) u) (embed_unit hu)
    refine ⟨fst x,mem_image_of_mem _ hx,fst y,mem_image_of_mem _ hy,?_⟩
    have hh := congrArg (fst (E:=E) (Z:=Z)) he
    simpa [WithLp.sub_fst,WithLp.smul_fst] using hh

lemma project_plus {d : ℝ} (hd : 0<d) (A : WB (Full E Z) d)
    (u : E) (hu : ‖u‖=1) :
    fst (plus A (embed u) (embed_unit hu))=plus (project A) u hu := by
  apply max_unique hd (project A) u hu
  have hm := plus_max hd A (embed u) (embed_unit hu)
  refine ⟨mem_image_of_mem _ hm.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [embed_inner] using hm.2 x hx

lemma project_haus_le {d : ℝ} (A B : WB (Full E Z) d) :
    hausdorffDist (project A).K (project B).K ≤ hausdorffDist A.K B.K := by
  apply hausdorffDist_le_of_mem_dist hausdorffDist_nonneg
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := B.compact.exists_infDist_eq_dist B.nonempty x
    refine ⟨fst y,mem_image_of_mem _ hy,(fst_dist_le x y).trans ?_⟩
    rw [←he]
    exact infDist_le_hausdorffDist_of_mem hx (haus_finite A B)
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,he⟩ := A.compact.exists_infDist_eq_dist A.nonempty y
    refine ⟨fst x,mem_image_of_mem _ hx,(fst_dist_le y x).trans ?_⟩
    rw [←he,hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hy (haus_finite B A)

end Baz
