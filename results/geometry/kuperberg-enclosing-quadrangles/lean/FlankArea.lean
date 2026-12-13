import PlaneXY
import PlanarArea
import Depth
import Mathlib.Analysis.Convex.Topology

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

def tri (b t w : XY) : Set XY := convexHull ℝ ({b,t,w}:Set XY)

theorem lin2dim (a b : ℝ) : IsLinearMap ℝ (fun p : XY => a*p.1+b*p.2) := by
  constructor
  · intro x y
    simp
    ring
  · intro c x
    simp
    ring

theorem tri_sep {S : Set XY} {b t w z : XY} {a c k : ℝ}
    (hv : Convex ℝ S) (hf : volume S ≠ ⊤)
    (hb : b∈S) (ht : t∈S) (hw : w∈S) (hz : z∈S)
    (hac : a≠0 ∨ c≠0)
    (b0 : a*b.1+c*b.2=k) (t0 : a*t.1+c*t.2=k)
    (w0 : a*w.1+c*w.2≤k) (z0 : k≤a*z.1+c*z.2) :
    triArea b t z + triArea b t w ≤ (volume S).toReal := by
  have hsub {v : XY} (hh : v ∈ S) : tri b t v ⊆ S := by
    apply convexHull_min _ hv
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hm : MeasurableSet (tri b t z) :=
    (Set.Finite.isCompact_convexHull ℝ (by simp : ({b,t,z}:Set XY).Finite)).measurableSet
  have hL : ∀ p ∈ tri b t w, a*p.1+c*p.2≤k := by
    apply convexHull_min _ (convex_halfSpace_le (lin2dim a c) k)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> simp [b0,t0,w0]
  have hR : ∀ p ∈ tri b t z, k≤a*p.1+c*p.2 := by
    apply convexHull_min _ (convex_halfSpace_ge (lin2dim a c) k)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> simp [b0,t0,z0]
  have hu := volume_union_of_sep hac hm hL hR
  have bound : volume (tri b t w ∪ tri b t z) ≤ volume S :=
    measure_mono (union_subset (hsub hw) (hsub hz))
  rw [hu] at bound
  unfold tri at bound
  rw [volume_triangle,volume_triangle] at bound
  have bb := ENNReal.toReal_mono hf bound
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (triArea_nonneg _ _ _),
    ENNReal.toReal_ofReal (triArea_nonneg _ _ _), add_comm] at bb
  exact bb

noncomputable def lowerDet (r t x y : ℝ) := (1+t)*(x-r)-(r-1)*(y-t)
noncomputable def upperDet (r t x y : ℝ) := (1-t)*(x-r)+(r-1)*(y-t)

theorem both_flanks_charged {S : Set XY} {r t x y : ℝ}
    (hv : Convex ℝ S) (hf : volume S ≠ ⊤)
    (hA : ((1,-1):XY)∈S) (hB : ((1,1):XY)∈S) (hT : ((r,t):XY)∈S)
    (hz : ((x,y):XY)∈S) (hr : 1<r) (hx : x≤r)
    (hbase : r-1≤(volume S).toReal) :
    max 0 (lowerDet r t x y)+max 0 (upperDet r t x y) ≤
      2*((volume S).toReal-(r-1)) := by
  have low : 0<lowerDet r t x y → lowerDet r t x y≤2*((volume S).toReal-(r-1)) := by
    intro hh
    have e := tri_sep hv hf hA hT hB hz (Or.inr (show -(r-1)≠0 by linarith))
      (a:=1+t) (k:=r+t) (by simp <;> ring) (by simp <;> ring)
      (by dsimp; linarith) (by simp; unfold lowerDet at hh; nlinarith only [hh])
    unfold triArea det2 at e
    simp only [Prod.fst_sub,Prod.snd_sub] at e
    norm_num at e
    have hd : (r-1)*(y+1)-(t+1)*(x-1)= -lowerDet r t x y := by unfold lowerDet; ring
    rw [hd,abs_neg,abs_of_pos hh,abs_of_pos (sub_pos.mpr hr)] at e
    linarith
  have up : 0<upperDet r t x y → upperDet r t x y≤2*((volume S).toReal-(r-1)) := by
    intro hh
    have e := tri_sep hv hf hB hT hA hz (Or.inr (show r-1≠0 by linarith))
      (a:=1-t) (k:=r-t) (by simp <;> ring) (by simp <;> ring)
      (by dsimp; linarith) (by simp; unfold upperDet at hh; nlinarith only [hh])
    unfold triArea det2 at e
    simp only [Prod.fst_sub,Prod.snd_sub] at e
    norm_num at e
    have hd : (r-1)*(y-1)-(t-1)*(x-1)=upperDet r t x y := by unfold upperDet; ring
    rw [hd,abs_of_pos hh] at e
    rw [abs_of_pos (sub_pos.mpr hr)] at e
    linarith
  have sums : lowerDet r t x y + upperDet r t x y≤0 := by
    rw [show lowerDet r t x y + upperDet r t x y = 2*(x-r) by unfold lowerDet upperDet;ring]
    linarith only [hx]
  by_cases e : 0<lowerDet r t x y
  · rw [max_eq_right e.le,max_eq_left (by linarith)]
    linarith [low e]
  · rw [max_eq_left (le_of_not_gt e),zero_add]
    by_cases q : 0<upperDet r t x y
    · rw [max_eq_right q.le]; exact up q
    · rw [max_eq_left (le_of_not_gt q)]; linarith

#print axioms both_flanks_charged
end OSP.Kuperberg
