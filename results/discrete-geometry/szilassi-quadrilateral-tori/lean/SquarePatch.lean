import Certified

open Finset Set Function Topology
open scoped BigOperators
noncomputable section
namespace Szilassi

variable {n:ℕ} (a b c d:Fin n)

abbrev FourDistinct : Prop :=
  a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d

abbrev UnitSquare := (Set.Icc (0:ℝ) 1)×(Set.Icc (0:ℝ) 1)

def squareWeights (x y:ℝ) (v:Fin n) : ℝ :=
  (1-max x y)*vertexWeight a v+max 0 (x-y)*vertexWeight b v+
    min x y*vertexWeight c v+max 0 (y-x)*vertexWeight d v

theorem squareWeights_first {x y:ℝ} (h:y≤x) :
    squareWeights a b c d x y =
      (fun v=>(1-x)*vertexWeight a v+(x-y)*vertexWeight b v+y*vertexWeight c v) := by
  funext v
  simp [squareWeights,max_eq_left h,min_eq_right h,max_eq_right (sub_nonneg.mpr h),
    max_eq_left (sub_nonpos.mpr h)]

theorem squareWeights_second {x y:ℝ} (h:x≤y) :
    squareWeights a b c d x y =
      (fun v=>(1-y)*vertexWeight a v+x*vertexWeight c v+(y-x)*vertexWeight d v) := by
  funext v
  simp [squareWeights,max_eq_right h,min_eq_left h,max_eq_right (sub_nonneg.mpr h),
    max_eq_left (sub_nonpos.mpr h)]

theorem squareWeights_in_first {x y:ℝ} (hx:x∈Set.Icc (0:ℝ) 1)
    (hy:y∈Set.Icc (0:ℝ) 1) (h:y≤x) : InSimplex {a,b,c} (squareWeights a b c d x y) := by
  rw [squareWeights_first a b c d h]
  refine ⟨?_,?_,?_⟩
  · intro v
    have H (u:Fin n) : 0≤vertexWeight u v := by
      by_cases h':v=u <;> simp [vertexWeight,h']
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (H a))
      (mul_nonneg (sub_nonneg.mpr h) (H b))) (mul_nonneg hy.1 (H c))
  · simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp [vertexWeight]
  · intro v hv
    have hv' : v≠a∧v≠b∧v≠c := by simpa [not_or] using hv
    simp [vertexWeight,hv'.1,hv'.2.1,hv'.2.2]

theorem squareWeights_in_second {x y:ℝ} (hx:x∈Set.Icc (0:ℝ) 1)
    (hy:y∈Set.Icc (0:ℝ) 1) (h:x≤y) : InSimplex {a,c,d} (squareWeights a b c d x y) := by
  rw [squareWeights_second a b c d h]
  refine ⟨?_,?_,?_⟩
  · intro v
    have H (u:Fin n) : 0≤vertexWeight u v := by
      by_cases h':v=u <;> simp [vertexWeight,h']
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (H a))
      (mul_nonneg hx.1 (H c))) (mul_nonneg (sub_nonneg.mpr h) (H d))
  · simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp [vertexWeight]
  · intro v hv
    have hv' : v≠a∧v≠c∧v≠d := by simpa [not_or] using hv
    simp [vertexWeight,hv'.1,hv'.2.1,hv'.2.2]

theorem continuous_squareWeights :
    Continuous (fun z:UnitSquare=>squareWeights a b c d z.1.1 z.2.1) := by
  unfold squareWeights
  apply continuous_pi
  intro v
  fun_prop

theorem squareWeights_recover (hD:FourDistinct a b c d) (x y:ℝ) :
    squareWeights a b c d x y b+squareWeights a b c d x y c=x∧
    squareWeights a b c d x y d+squareWeights a b c d x y c=y := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩:=hD
  rcases le_total x y with h|h
  · rw [squareWeights_second a b c d h]
    simp [vertexWeight,hbc,hbd,hcd,hab.symm,hac.symm,had.symm,hcd.symm]
  · rw [squareWeights_first a b c d h]
    simp [vertexWeight,hbc,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]

theorem three_weight_decomp {p q r:Fin n} (hpq:p≠q) (hpr:p≠r) (hqr:q≠r)
    {w:Fin n→ℝ} (hw:InSimplex {p,q,r} w) :
    w=(fun v=>w p*vertexWeight p v+w q*vertexWeight q v+w r*vertexWeight r v) := by
  funext v
  by_cases hvp:v=p
  · subst v
    simp [vertexWeight,hpq,hpr]
  by_cases hvq:v=q
  · subst v
    simp [vertexWeight,hvp,hqr]
  by_cases hvr:v=r
  · subst v
    simp [vertexWeight,hvp,hvq]
  have hz:=hw.2.2 v (by simp [hvp,hvq,hvr])
  simp [vertexWeight,hvp,hvq,hvr,hz]

theorem three_weight_sum {p q r:Fin n} (hpq:p≠q) (hpr:p≠r) (hqr:q≠r)
    {w:Fin n→ℝ} (hw:InSimplex {p,q,r} w) : w p+w q+w r=1 := by
  have E : ∑ v∈({p,q,r}:Finset (Fin n)),w v=1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun v _ hv=>hw.2.2 v hv)]
    exact hw.2.1
  simp [hpq,hpr,hqr,add_assoc] at E ⊢
  linarith

theorem reconstruct_first (hD:FourDistinct a b c d) {w:Fin n→ℝ}
    (hw:InSimplex {a,b,c} w) : ∃ z:UnitSquare,squareWeights a b c d z.1.1 z.2.1=w := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩:=hD
  have E:=three_weight_sum hab hac hbc hw
  let x:=w b+w c
  let y:=w c
  have hx:x∈Set.Icc (0:ℝ) 1:=⟨by dsimp [x]; linarith [hw.1 b,hw.1 c],by dsimp [x]; linarith [hw.1 a]⟩
  have hy:y∈Set.Icc (0:ℝ) 1:=⟨hw.1 c,by dsimp [y]; linarith [hw.1 a,hw.1 b]⟩
  refine ⟨(⟨x,hx⟩,⟨y,hy⟩),?_⟩
  change squareWeights a b c d x y=w
  rw [squareWeights_first a b c d (by dsimp [x,y]; linarith [hw.1 b])]
  rw [three_weight_decomp hab hac hbc hw]
  funext v
  dsimp [x,y]
  have H:1-(w b+w c)=w a := by linarith
  rw [H]
  ring

theorem reconstruct_second (hD:FourDistinct a b c d) {w:Fin n→ℝ}
    (hw:InSimplex {a,c,d} w) : ∃ z:UnitSquare,squareWeights a b c d z.1.1 z.2.1=w := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩:=hD
  have E:=three_weight_sum hac had hcd hw
  let x:=w c
  let y:=w c+w d
  have hx:x∈Set.Icc (0:ℝ) 1:=⟨hw.1 c,by dsimp [x]; linarith [hw.1 a,hw.1 d]⟩
  have hy:y∈Set.Icc (0:ℝ) 1:=⟨by dsimp [y]; linarith [hw.1 c,hw.1 d],by dsimp [y]; linarith [hw.1 a]⟩
  refine ⟨(⟨x,hx⟩,⟨y,hy⟩),?_⟩
  change squareWeights a b c d x y=w
  rw [squareWeights_second a b c d (by dsimp [x,y]; linarith [hw.1 d])]
  rw [three_weight_decomp hac had hcd hw]
  funext v
  dsimp [x,y]
  have H:1-(w c+w d)=w a := by linarith
  rw [H]
  ring

def patch (P:Fin n→Row) : Set Point :=
  simplexImage P {a,b,c}∪simplexImage P {a,c,d}

def squareMap (P:Fin n→Row) (z:UnitSquare) : patch a b c d P :=
  ⟨bary P (squareWeights a b c d z.1.1 z.2.1),by
    rcases le_total z.2.1 z.1.1 with h|h
    · exact Or.inl ⟨_,squareWeights_in_first a b c d z.1.2 z.2.2 h,rfl⟩
    · exact Or.inr ⟨_,squareWeights_in_second a b c d z.1.2 z.2.2 h,rfl⟩⟩

theorem squareMap_surjective (P:Fin n→Row) (hD:FourDistinct a b c d) :
    Surjective (squareMap a b c d P) := by
  rintro ⟨p,hp⟩
  rcases hp with ⟨w,hw,hwp⟩|⟨w,hw,hwp⟩
  · obtain ⟨z,hz⟩ := reconstruct_first a b c d hD hw
    refine ⟨z,Subtype.ext ?_⟩
    change bary P (squareWeights a b c d z.1.1 z.2.1)=p
    rwa [hz]
  · obtain ⟨z,hz⟩ := reconstruct_second a b c d hD hw
    refine ⟨z,Subtype.ext ?_⟩
    change bary P (squareWeights a b c d z.1.1 z.2.1)=p
    rwa [hz]

theorem squareMap_injective (P:Fin n→Row) (hD:FourDistinct a b c d)
    {m:ℕ} (T:Fin m→Tri n)
    (h1:∃ i:Fin m,vertices (T i)={a,b,c})
    (h2:∃ i:Fin m,vertices (T i)={a,c,d})
    (hI:Injective (baryMap P T)) : Injective (squareMap a b c d P) := by
  obtain ⟨i,hi⟩:=h1
  obtain ⟨j,hj⟩:=h2
  have H (z:UnitSquare) :
      ∃ k:Fin m,InSimplex (vertices (T k)) (squareWeights a b c d z.1.1 z.2.1) := by
    rcases le_total z.2.1 z.1.1 with h|h
    · exact ⟨i,by rw [hi]; exact squareWeights_in_first a b c d z.1.2 z.2.2 h⟩
    · exact ⟨j,by rw [hj]; exact squareWeights_in_second a b c d z.1.2 z.2.2 h⟩
  intro x y he
  let X:Realization T:=⟨squareWeights a b c d x.1.1 x.2.1,H x⟩
  let Y:Realization T:=⟨squareWeights a b c d y.1.1 y.2.1,H y⟩
  have E : X=Y := hI (congrArg Subtype.val he)
  have W := congrArg Subtype.val E
  change squareWeights a b c d x.1.1 x.2.1=squareWeights a b c d y.1.1 y.2.1 at W
  obtain ⟨Hx1,Hx2⟩:=squareWeights_recover a b c d hD x.1.1 x.2.1
  obtain ⟨Hy1,Hy2⟩:=squareWeights_recover a b c d hD y.1.1 y.2.1
  rw [W] at Hx1 Hx2
  exact Prod.ext (Subtype.ext (Hx1.symm.trans Hy1)) (Subtype.ext (Hx2.symm.trans Hy2))

theorem square_patch_homeomorphism (P:Fin n→Row) (hD:FourDistinct a b c d)
    {m:ℕ} (T:Fin m→Tri n)
    (h1:∃ i:Fin m,vertices (T i)={a,b,c})
    (h2:∃ i:Fin m,vertices (T i)={a,c,d})
    (hI:Injective (baryMap P T)) : Nonempty (UnitSquare ≃ₜ patch a b c d P) := by
  have hcont : Continuous (squareMap a b c d P) :=
    ((continuous_bary P).comp (continuous_squareWeights a b c d)).subtype_mk _
  have hb : Bijective (squareMap a b c d P) :=
    ⟨squareMap_injective a b c d P hD T h1 h2 hI,squareMap_surjective a b c d P hD⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨hcont,hb⟩).homeomorph _⟩

end Szilassi
