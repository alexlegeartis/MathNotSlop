import Strips
import Budget

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

theorem strip_triangle_budget {K : Set XY} {f : XY → ℝ} {a b d : XY}
    (hcv : Convex ℝ K) (hhalf : Convex ℝ {p | 1 ≤ f p})
    (ha : a ∈ K) (hb : b ∈ K) (hd : d ∈ K)
    (fa : 1 ≤ f a) (fb : 1 ≤ f b) (fd : 1 ≤ f d)
    (hf : volume K ≠ ⊤) :
    triArea a b d ≤ (volume (strip K f)).toReal := by
  have ss : tri a b d ⊆ strip K f := by
    apply convexHull_min _ (hcv.inter hhalf)
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨ha,fa⟩
    · exact ⟨hb,fb⟩
    · exact ⟨hd,fd⟩
  have hs := measure_mono ss (μ := volume)
  unfold tri at hs
  rw [volume_triangle] at hs
  have hfin : volume (strip K f) ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  simpa [ENNReal.toReal_ofReal (triArea_nonneg _ _ _)] using ENNReal.toReal_mono hfin hs

theorem sum_of_strip_excesses
    {K : Set XY} (hm : MeasurableSet K) (hf : volume K ≠ ⊤)
    (hbox : unitSquare ⊆ K) (hc : ∀ p ∈ K, |p.1| ≤ 1 ∨ |p.2| ≤ 1) :
    (volume K).toReal = 4 +
      (volume (strip K Prod.fst)).toReal + (volume (strip K (fun p => -p.1))).toReal +
      (volume (strip K Prod.snd)).toReal + (volume (strip K (fun p => -p.2))).toReal := by
  have hh (f : XY → ℝ) : volume (strip K f) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have hc' := congrArg ENNReal.toReal (cross_strips hm hbox hc)
  have hf₁ := hh Prod.fst
  have hf₂ := hh (fun p => -p.1)
  have hf₃ := hh Prod.snd
  have hf₄ := hh (fun p => -p.2)
  rw [ENNReal.toReal_add (by simp [hf₁,hf₂,hf₃]) hf₄,
    ENNReal.toReal_add (by simp [hf₁,hf₂]) hf₃,
    ENNReal.toReal_add (by simp [hf₁]) hf₂,
    ENNReal.toReal_add (by simp) hf₁] at hc'
  simpa using hc'

theorem exact_strip_cost {K : Set XY} (hm : MeasurableSet K) (hf : volume K ≠ ⊤)
    (hv : Convex ℝ K) (hbox : unitSquare ⊆ K)
    (hc : ∀ p ∈ K, |p.1| ≤ 1 ∨ |p.2| ≤ 1)
    {r l t b E W N S : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) (ht : 1 ≤ t) (hb : 1 ≤ b)
    (hrK : ((r,E):XY)∈K) (hlK : ((-l,W):XY)∈K)
    (htK : ((N,t):XY)∈K) (hbK : ((S,-b):XY)∈K)
    (hmin : 8 ≤ (l+r)*(b+t)) (hsmall : (volume K).toReal ≤ M) :
    let aE := (volume (strip K Prod.fst)).toReal - (r-1)
    let aW := (volume (strip K fun p => -p.1)).toReal - (l-1)
    let aN := (volume (strip K Prod.snd)).toReal - (t-1)
    let aS := (volume (strip K fun p => -p.2)).toReal - (b-1)
    let A := 2*aE/(l+r)+2*aW/(l+r)+2*aN/(b+t)+2*aS/(b+t)
    0 ≤ aE ∧ 0 ≤ aW ∧ 0 ≤ aN ∧ 0 ≤ aS ∧
      (((l+r)*(b+t)-8)/((l+r)*(b+t)) + A + A^2/4 < 7/500) := by
  have h11 : ((1,1):XY)∈K := hbox (by norm_num [unitSquare])
  have h1n : ((1,-1):XY)∈K := hbox (by norm_num [unitSquare])
  have hn1 : ((-1,1):XY)∈K := hbox (by norm_num [unitSquare])
  have hnn : ((-1,-1):XY)∈K := hbox (by norm_num [unitSquare])
  have hhalf (a b : ℝ) : Convex ℝ {p : XY | 1 ≤ a*p.1+b*p.2} := convex_halfSpace_ge (lin2dim a b) 1
  have pE := strip_triangle_budget (f := Prod.fst) hv (by simpa using hhalf 1 0)
    h1n h11 hrK (by norm_num) (by norm_num) hr hf
  have pW := strip_triangle_budget (f := fun p => -p.1) hv (by simpa using hhalf (-1) 0)
    hn1 hnn hlK (by norm_num) (by norm_num) (by simpa using hl) hf
  have pN := strip_triangle_budget (f := Prod.snd) hv (by simpa using hhalf 0 1)
    h11 hn1 htK (by norm_num) (by norm_num) ht hf
  have pS := strip_triangle_budget (f := fun p => -p.2) hv (by simpa using hhalf 0 (-1))
    hnn h1n hbK (by norm_num) (by norm_num) (by simpa using hb) hf
  have htrE : triArea ((1,-1):XY) (1,1) (r,E) = r-1 := by
    simp [triArea,det2,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)] <;> ring
  have htrW : triArea ((-1,1):XY) (-1,-1) (-l,W) = l-1 := by
    simp [triArea,det2,show -l-(-1) = -(l-1) by ring, abs_mul,abs_of_nonpos (sub_nonpos.mpr hl)] <;> ring
  have htrN : triArea ((1,1):XY) (-1,1) (N,t) = t-1 := by
    simp [triArea,det2,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)] <;> ring
  have htrS : triArea ((-1,-1):XY) (1,-1) (S,-b) = b-1 := by
    simp [triArea,det2,show -b-(-1) = -(b-1) by ring, abs_mul,abs_of_nonpos (sub_nonpos.mpr hb)] <;> ring
  rw [htrE] at pE
  rw [htrW] at pW
  rw [htrN] at pN
  rw [htrS] at pS
  have hsum := sum_of_strip_excesses hm hf hbox hc
  intro aE aW aN aS A
  have a0E : 0 ≤ aE := sub_nonneg.mpr pE
  have a0W : 0 ≤ aW := sub_nonneg.mpr pW
  have a0N : 0 ≤ aN := sub_nonneg.mpr pN
  have a0S : 0 ≤ aS := sub_nonneg.mpr pS
  have hx : 0 < l+r := by linarith
  have hy : 0 < b+t := by linarith
  have hs : l+r+(b+t)+(aE+aW+aN+aS) ≤ M := by
    dsimp [aE,aW,aN,aS]
    linarith
  have e0 : 0 ≤ aE+aW+aN+aS := by positivity
  have hL : 0<L := by norm_num [L]
  have hLx := width_lower hx hy hmin (by linarith)
  have hLy := width_lower hy hx (by rwa [mul_comm]) (by linarith)
  refine ⟨a0E,a0W,a0N,a0S,box_budget hx hy hmin e0 hs ?_ ?_⟩
  · dsimp [A]; positivity
  · dsimp [A]
    have bE := div_le_div_of_nonneg_left (show 0≤2*aE by positivity) hL hLx.le
    have bW := div_le_div_of_nonneg_left (show 0≤2*aW by positivity) hL hLx.le
    have bN := div_le_div_of_nonneg_left (show 0≤2*aN by positivity) hL hLy.le
    have bS := div_le_div_of_nonneg_left (show 0≤2*aS by positivity) hL hLy.le
    rw [show 2*(aE+aW+aN+aS)/L = 2*aE/L+2*aW/L+2*aN/L+2*aS/L by ring]
    linarith
#print axioms exact_strip_cost
end OSP.Kuperberg
