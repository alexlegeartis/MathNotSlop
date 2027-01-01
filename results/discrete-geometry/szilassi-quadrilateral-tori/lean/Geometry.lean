import Core
import Mathlib.LinearAlgebra.AffineSpace.Independent

open Finset Set Function Topology
open scoped BigOperators
noncomputable section
namespace Szilassi

variable {n:ℕ} (P:Fin n→Row)

-- A signed separator forces every coefficient outside the common face
-- to vanish. The proof uses exact affine evaluation, not numerical gaps.
theorem support_inter {A B:Finset (Fin n)} {c:Row}
    (hP:∀ v,0<P v 3) (hc:Separates P A B c)
    {x y:Fin n→ℝ} (hx:InSimplex A x) (hy:InSimplex B y)
    (hxy:bary P x=bary P y) :
    InSimplex (A∩B) x ∧ InSimplex (A∩B) y := by
  let f (v:Fin n) := affine c (point (P v))
  have ha (v:Fin n) : 0≤x v*f v := by
    by_cases h:v∈A
    · have h' := (hc v).1 h
      by_cases hB:v∈B
      · have hz := affine_point_zero (hP v) (by simpa [hB] using h')
        simp [f,hz]
      · have hp := affine_point_pos (hP v) (by simpa [hB] using h')
        exact mul_nonneg (hx.1 v) hp.le
    · simp [hx.2.2 v h]
  have hb (v:Fin n) : y v*f v≤0 := by
    by_cases h:v∈B
    · have h' := (hc v).2 h
      by_cases hA:v∈A
      · have hz := affine_point_zero (hP v) (by simpa [hA] using h')
        simp [f,hz]
      · have hp := affine_point_neg (hP v) (by simpa [hA] using h')
        exact mul_nonpos_of_nonneg_of_nonpos (hy.1 v) hp.le
    · simp [hy.2.2 v h]
  have he : ∑ v,x v*f v=∑ v,y v*f v := by
    change ∑ v,x v*affine c (point (P v))=∑ v,y v*affine c (point (P v))
    rw [←affine_bary P c x hx.2.1,←affine_bary P c y hy.2.1,hxy]
  have ha0 : ∑ v,x v*f v=0 := by
    have H1 := Finset.sum_nonneg (s:=Finset.univ) (fun v _=>ha v)
    have H2 := Finset.sum_nonpos (s:=Finset.univ) (fun v _=>hb v)
    linarith
  have hb0 : ∑ v,y v*f v=0 := by linarith
  refine ⟨⟨hx.1,hx.2.1,?_⟩,⟨hy.1,hy.2.1,?_⟩⟩
  · intro v hv
    by_cases hA:v∈A
    · have hB : v∉B := fun H=>hv (mem_inter.mpr ⟨hA,H⟩)
      have hd : 0<f v := affine_point_pos (hP v) (by simpa [hB] using (hc v).1 hA)
      have H := Finset.single_le_sum (fun j (_:j∈Finset.univ)=>ha j) (mem_univ v)
      rw [ha0] at H
      by_contra hn
      have hp := mul_pos (lt_of_le_of_ne (hx.1 v) (Ne.symm hn)) hd
      linarith
    · exact hx.2.2 v hA
  · intro v hv
    by_cases hB:v∈B
    · have hA : v∉A := fun H=>hv (mem_inter.mpr ⟨H,hB⟩)
      have hd : f v<0 := affine_point_neg (hP v) (by simpa [hA] using (hc v).2 hB)
      have H := Finset.single_le_sum (fun j (_:j∈Finset.univ)=>neg_nonneg.mpr (hb j)) (mem_univ v)
      rw [Finset.sum_neg_distrib,hb0,neg_zero] at H
      by_contra hn
      have hp := mul_neg_of_pos_of_neg (lt_of_le_of_ne (hy.1 v) (Ne.symm hn)) hd
      linarith
    · exact hy.2.2 v hB

-- A functional isolating one vertex retrieves its affine coefficient.
theorem isolate_sum {S:Finset (Fin n)} {v:Fin n} {c:Row}
    (hP:∀ u,0<P u 3) (hc:Isolates P S v c)
    (w:Fin n→ℝ) (hw:∀ u,u∉S→w u=0) :
    ∑ u,w u*affine c (point (P u))=w v*affine c (point (P v)) := by
  apply Finset.sum_eq_single v
  · intro u hu huv
    by_cases H:u∈S
    · rw [affine_point_zero (hP u) (hc.2 u H huv),mul_zero]
    · rw [hw u H,zero_mul]
  · simp

theorem same_simplex_injective {S:Finset (Fin n)}
    (hP:∀ u,0<P u 3)
    (hi:∀ v∈S,∃ c:Row,Isolates P S v c)
    {x y:Fin n→ℝ} (hx:InSimplex S x) (hy:InSimplex S y)
    (hxy:bary P x=bary P y) : x=y := by
  funext v
  by_cases hv:v∈S
  · obtain ⟨c,hc⟩ := hi v hv
    have E : x v*affine c (point (P v))=y v*affine c (point (P v)) := by
      rw [←isolate_sum P hP hc x hx.2.2,←isolate_sum P hP hc y hy.2.2,
        ←affine_bary P c x hx.2.1,←affine_bary P c y hy.2.1,hxy]
    exact mul_right_cancel₀ (affine_point_pos (hP v) hc.1).ne' E
  · exact (hx.2.2 v hv).trans (hy.2.2 v hv).symm

theorem simplex_mono {A B:Finset (Fin n)} (hAB:A⊆B)
    {w:Fin n→ℝ} (h:InSimplex A w) : InSimplex B w :=
  ⟨h.1,h.2.1,fun v hv=>h.2.2 v (fun H=>hv (hAB H))⟩

theorem separated_intersection {A B:Finset (Fin n)} {c:Row}
    (hP:∀ v,0<P v 3) (hc:Separates P A B c) :
    simplexImage P A∩simplexImage P B=simplexImage P (A∩B) := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,hxy⟩⟩
    exact ⟨x,(support_inter P hP hc hx hy hxy.symm).1,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,simplex_mono Finset.inter_subset_left hx,rfl⟩,
      ⟨x,simplex_mono Finset.inter_subset_right hx,rfl⟩⟩

theorem baryMap_injective {m:ℕ} (T:Fin m→Tri n)
    (hP:∀ v,0<P v 3)
    (hi:∀ i:Fin m,∀ v∈vertices (T i),∃ c:Row,Isolates P (vertices (T i)) v c)
    (hs:∀ i j:Fin m,i≠j→∃ c:Row,Separates P (vertices (T i)) (vertices (T j)) c) :
    Function.Injective (baryMap P T) := by
  intro x y he
  obtain ⟨i,hx⟩ := x.property
  obtain ⟨j,hy⟩ := y.property
  change bary P x.1=bary P y.1 at he
  apply Subtype.ext
  by_cases h:i=j
  · subst j
    exact same_simplex_injective P hP (hi i) hx hy he
  · obtain ⟨c,hc⟩ := hs i j h
    obtain ⟨hx',hy'⟩ := support_inter P hP hc hx hy he
    exact same_simplex_injective P hP (hi i) hx (simplex_mono Finset.inter_subset_left hy') he

-- The certificate defines a genuine affine plane, and the complete
-- affine triangle is contained in it.
theorem simplex_in_plane {A S:Finset (Fin n)} {c:Row}
    (hP:∀ v,0<P v 3) (hc:FacePlane P S c) (hAS:A⊆S) :
    simplexImage P A⊆{z|affine c z=0} := by
  rintro z ⟨w,hw,rfl⟩
  change affine c (bary P w)=0
  rw [affine_bary P c w hw.2.1]
  apply Finset.sum_eq_zero
  intro v hv
  by_cases hA:v∈A
  · rw [affine_point_zero (hP v) (by simpa [hAS hA] using hc.2 v),mul_zero]
  · rw [hw.2.2 v hA,zero_mul]

end Szilassi
