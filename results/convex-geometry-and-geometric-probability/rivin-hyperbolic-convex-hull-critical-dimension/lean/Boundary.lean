import Family

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

lemma dist_le_of_sd {m:ℕ} {a b:X m} {r:ℝ} (hr:0≤r) (h:sd a b≤r^2) :
    dist a b≤r:=by
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · apply (dist_pi_le_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    exact coord_bound hr ((coord_sq_left a b i).trans h)
  · apply (dist_pi_le_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    exact coord_bound hr ((coord_sq_right a b i).trans h)

def finiteLimit {m:ℕ} (F:Set (V m)) : Set (X m) :=
  {x | ∀ ε:ℝ,0<ε→∃ p∈hull F,dist p.1 x<ε ∧ p.2<ε}

lemma vertical_ray {m:ℕ} {F:Set (V m)} {s:X m} (hs:s∈finiteIdeal F) {t:ℝ} (ht:0<t) :
    (s,t)∈hull F:=by
  refine ⟨ht,fun w b h=>h _ hs,?_⟩
  intro c r hr H
  exact (H s hs).trans (le_add_of_nonneg_right (by positivity))

/-- The finite-coordinate ideal limit set is exactly the prescribed
    compact set. The actual hull contains every vertical ray; the
    hemisphere near-ideal bound excludes extra finite endpoints. -/
theorem finiteLimit_eq {m:ℕ} (D:Family m) :
    finiteLimit (Fset D)=finiteIdeal (Fset D):=by
  ext x
  constructor
  · intro hx
    rw [←(finiteIdeal_compact D).isClosed.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p,hp,hx',ht⟩:=hx (ε/4) (by linarith)
    obtain ⟨s,hs,H⟩:=near_ideal hp
    have Hs:=dist_le_of_sd (by linarith [hp.1] : 0≤2*p.2) H.le
    refine ⟨s,hs,?_⟩
    have Ht:=dist_triangle x p.1 s
    rw [dist_comm x p.1,dist_comm p.1 s] at Ht
    linarith
  · intro hx ε hε
    refine ⟨(x,ε/2),vertical_ray hx (by linarith),?_⟩
    simp
    linarith

theorem infinity_limit {m:ℕ} (D:Family m) :
    ∀ R:ℝ,∃ p∈hull (Fset D),R<p.2:=by
  intro R
  let t:=max (R+1) 1
  have ht:0<t:=(by norm_num : (0:ℝ)<1).trans_le (le_max_right _ _)
  have hz:base (0:V m)∈finiteIdeal (Fset D):=finiteIdeal_base (F_zero D)
  exact ⟨(base 0,t),vertical_ray hz ht,(by linarith [le_max_left (R+1) (1:ℝ)])⟩

end RH
