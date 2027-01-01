import Geometry
import Mathlib.Analysis.Convex.Extreme
open Set
namespace Honey
noncomputable section
def edgeEval (q : Polygon) (i : Fin 6) (p : Raw) : ℝ := det (side q i) (p-q i)
theorem eval_start (q : Polygon) (i : Fin 6) : edgeEval q i (q i)=0 := by simp [edgeEval,det]
theorem eval_end (q : Polygon) (i : Fin 6) : edgeEval q i (q (i+1))=0 := by simp [edgeEval,side,det]; ring
theorem eval_mix (q : Polygon) (i : Fin 6) (x y : Raw) (a b : ℝ) (hab : a+b=1) :
    edgeEval q i (a•x+b•y)=a*edgeEval q i x+b*edgeEval q i y := by
  have E : a•x+b•y-q i=a•(x-q i)+b•(y-q i) := by
    simp only [smul_sub]
    rw [show (a•x-a•q i)+(b•y-b•q i)=a•x+b•y-(a•q i+b•q i) by abel,
      ← add_smul,hab,one_smul]
  unfold edgeEval
  rw [E]
  simp [det,smul_eq_mul] <;> ring
def Edge (q : Polygon) (i : Fin 6) := segment ℝ (q i) (q (i+1))
theorem edge_support {q : Polygon} (h : StrictHex q) (i : Fin 6) (p : Raw) (hp : p∈tile q) :
    0≤edgeEval q i p ∧ (edgeEval q i p=0 → p∈Edge q i) := by
  let S : Set Raw := {x | 0≤edgeEval q i x ∧ (edgeEval q i x=0 → x∈Edge q i)}
  have cv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ edgeEval q i x ∧ _ at hx
    change 0 ≤ edgeEval q i y ∧ _ at hy
    change 0 ≤ edgeEval q i (a•x+b•y) ∧ _
    rw [eval_mix q i x y a b hab]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),fun he => ?_⟩
    by_cases hₐ : a=0
    · have hᵦ : b=1 := by linarith
      have hy0 : edgeEval q i y=0 := by simpa [hₐ,hᵦ] using he
      simpa [hₐ,hᵦ] using hy.2 hy0
    by_cases hᵦ : b=0
    · have hₐ' : a=1 := by linarith
      have hx0 : edgeEval q i x=0 := by simpa [hₐ',hᵦ] using he
      simpa [hₐ',hᵦ] using hx.2 hx0
    have ax : a*edgeEval q i x=0 := by linarith [mul_nonneg ha hx.1,mul_nonneg hb hy.1]
    have by' : b*edgeEval q i y=0 := by linarith [mul_nonneg ha hx.1,mul_nonneg hb hy.1]
    exact (convex_segment (q i) (q (i+1))) (hx.2 ((mul_eq_zero.mp ax).resolve_left hₐ))
      (hy.2 ((mul_eq_zero.mp by').resolve_left hᵦ)) ha hb hab
  have inc : range q ⊆ S := by
    rintro _ ⟨j,rfl⟩
    by_cases e : j=i
    · subst j
      exact ⟨by rw [eval_start],fun _ => left_mem_segment ℝ _ _⟩
    by_cases e' : j=i+1
    · subst j
      exact ⟨by rw [eval_end],fun _ => right_mem_segment ℝ _ _⟩
    have H := h.2 i j e e'
    exact ⟨H.le,fun hz => False.elim (H.ne' hz)⟩
  exact convexHull_min inc cv hp
theorem actual_edge {q : Polygon} (h : StrictHex q) (i : Fin 6) :
    tile q ∩ {p | edgeEval q i p=0} = Edge q i := by
  ext p
  constructor
  · intro hp; exact (edge_support h i p hp.1).2 hp.2
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨(tile_convex q) (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self (i+1))) ha hb hab,?_⟩
    change edgeEval q i (a • q i+b • q (i+1))=0
    rw [eval_mix q i _ _ _ _ hab,eval_start,eval_end]
    ring
theorem pred_ne : ∀ i : Fin 6, i-1≠i ∧ i-1≠i+1 := by decide +kernel
theorem pred_succ : ∀ i : Fin 6, (i-1)+1=i := by decide +kernel
theorem actual_vertices {q : Polygon} (h : StrictHex q) : (tile q).extremePoints ℝ = range q := by
  apply Subset.antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨i,rfl⟩
    refine ⟨subset_convexHull ℝ _ (mem_range_self i),?_⟩
    intro x hx y hy H
    obtain ⟨a,b,ha,hb,hab,E⟩ := H
    have xzero (j : Fin 6) (hj : edgeEval q j (q i)=0) : edgeEval q j x=0 := by
      have T := eval_mix q j x y a b hab
      rw [E,hj] at T
      have A := mul_nonneg ha.le (edge_support h j x hx).1
      have B := mul_nonneg hb.le (edge_support h j y hy).1
      have ax : a*edgeEval q j x=0 := by linarith
      exact (mul_eq_zero.mp ax).resolve_left ha.ne'
    have h₀ := xzero i (eval_start q i)
    have Eprev := eval_end q (i-1)
    rw [pred_succ] at Eprev
    have h₁ := xzero (i-1) Eprev
    obtain ⟨α,β,hα,hβ,hαβ,D⟩ := (edge_support h (i-1) x hx).2 h₁
    rw [pred_succ] at D
    have B := eval_mix q i (q (i-1)) (q i) α β hαβ
    rw [D,h₀,eval_start] at B
    have P := h.2 i (i-1) (pred_ne i).1 (pred_ne i).2
    have P' : edgeEval q i (q (i-1)) > 0 := P
    have e : α=0 := (mul_eq_zero.mp (show α*edgeEval q i (q (i-1))=0 by linarith)).resolve_right P'.ne'
    have e' : β=1 := by linarith
    simpa [e,e'] using D.symm
theorem shared_edge {p : Assignment} {c d : Cell} {i j : Fin 6} (h : sameSide c d i j) :
    OnEdge p c i=OnEdge p d j := by
  unfold OnEdge polygon
  rw [h.1,h.2,segment_symm]
end
end Honey
