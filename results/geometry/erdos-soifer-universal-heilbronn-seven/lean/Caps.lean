import Plane
import Mathlib.Analysis.LocallyConvex.Separation
import Normalize
open Set MeasureTheory
noncomputable section
namespace Soifer

lemma volR (S : Set Pt) : volume.real (R '' S) = volume.real S := by
  rw [R_eq,volR_place]; norm_num [det]

section
variable {K : Set Pt}
/-- A support at (1,0), expressed in the two adjacent edge coordinates. -/
def Support (K : Set Pt) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ ∀ z ∈ K, z.1+z.2-1 ≤ p*z.2
theorem Hex.support (H : Hex K) : ∃ p, Support K p := by
  obtain ⟨g,hg,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    H.convex H.a.2 H.full
  have lin (z : Pt) : g z = z.1*g (1,0) + z.2*g (0,1) := by
    calc
      _ = g (z.1 • ((1,0):Pt) + z.2 • ((0,1):Pt)) := by congr 1; ext <;> simp
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul]
  have h0 := hmax _ H.f.1
  rw [lin (1,-1)] at h0
  simp at h0
  have h1 := hmax _ H.b.1
  have ha : 0 < g (1,0) := by
    by_contra! le
    have e : g (1,0) = 0 := by linarith
    have e' : g (0,1) = 0 := by linarith
    exact hg (by apply ContinuousLinearMap.ext; intro z; rw [lin z]; simp [e,e'])
  refine ⟨1-g (0,1)/g (1,0),sub_nonneg.mpr ((div_le_one ha).2 h1),
    sub_le_self _ (div_nonneg (by linarith) ha.le),?_⟩
  intro z hz
  have b := hmax _ hz
  rw [lin z] at b
  field_simp
  linarith
end

/-!
In the wedge between (1,0) and (0,1) the exterior cap has x+y ≥ 1.
The support at (1,0) traps it in a triangle of doubled area p, the
support at (0,1) in a triangle of doubled area 1-q. Near saturation
of the first estimate forces a point close to the tip (p,1).
-/
def wedge (K : Set Pt) := K ∩ {z | 0 ≤ z.1 ∧ 0 ≤ z.2}
def cap (K : Set Pt) := wedge K ∩ {z | 1 ≤ z.1 + z.2}
def mass (K : Set Pt) := 2 * volume.real (cap K)
def Corner (K : Set Pt) :=
  ∃ z ∈ K, 99/100 ≤ z.1 ∧ z.1 ≤ 1 ∧ 99/100 ≤ z.2 ∧ z.2 ≤ 1
variable {K : Set Pt} {p q : ℝ}

lemma Body.wedge (H : Body K) : IsCompact (Soifer.wedge K) :=
  H.compact.inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd))
lemma Body.cap (H : Body K) : IsCompact (Soifer.cap K) :=
  H.wedge.inter_right (isClosed_le continuous_const (continuous_fst.add continuous_snd))

lemma inCap {z : Pt} (hp : Support K p) (hq : Support (turn K) q)
    (hz : z ∈ cap K) :
    z.1 ≤ 1 ∧ z.2 ≤ 1 ∧ z.1 + z.2 - 1 ≤ p*z.2 ∧ z.1 + z.2 - 1 ≤ (1-q)*z.1 := by
  have a := hp.2.2 z hz.1.1
  have hz' : (z.1+z.2,-z.1) ∈ turn K := by
    rw [turn,mem_preimage,show R (z.1+z.2,-z.1) = z by ext <;> simp [R]]
    exact hz.1.1
  have b := hq.2.2 _ hz'
  dsimp at b
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hp.2.1 hz.1.2.2],
    by nlinarith [mul_nonneg hq.1 hz.1.2.1], a, by linarith⟩

def roof (p : ℝ) := tri (1,0) (0,1) (p,1)

lemma roof_mem {x y : ℝ} (hp : 0 ≤ p) (hy : y ≤ 1) (hy' : 0 ≤ y)
    (hd : 1 ≤ x+y) (he : x+y-1 ≤ p*y) : (x,y) ∈ roof p := by
  rcases hp.eq_or_lt with e|e
  · subst p
    exact tri_mem (s := y) (t := 0) hy' le_rfl (by linarith)
      (by ext <;> simp [place]; linarith)
  let t := (x+y-1)/p
  have ht : 0 ≤ t := div_nonneg (by linarith) hp
  have hty : t ≤ y := (div_le_iff₀ e).2 (by linarith)
  have htp : t*p = x+y-1 := div_mul_cancel₀ _ e.ne'
  exact tri_mem (s := y-t) (t := t) (by linarith) ht (by linarith)
    (by ext <;> simp [place]; linarith)

lemma cap_roof (hp : Support K p) (hq : Support (turn K) q) : cap K ⊆ roof p := by
  rintro ⟨x,y⟩ h
  have a := inCap hp hq h
  exact roof_mem hp.1 a.2.1 h.1.2.2 h.2 a.2.2.1

lemma vol_roof (hp : 0 ≤ p) : volume.real (roof p) = p/2 := by
  rw [roof,vol_tri]
  have e : br (1,0) (0,1) (p,1) = -p := by simp [br,det]; ring
  rw [e,abs_neg,abs_of_nonneg hp]

lemma cap_bounds (hp : Support K p) (hq : Support (turn K) q) :
    mass K ≤ p ∧ mass K ≤ 1-q := by
  have h₁ := measureReal_mono (cap_roof hp hq) ((compact_tri _ _ _).measure_lt_top.ne)
    (μ := volume)
  rw [vol_roof hp.1] at h₁
  let S := place 0 (0,1) (1,0)
  have h₂ : S '' cap K ⊆ roof (1-q) := by
    rintro _ ⟨⟨x,y⟩,h,rfl⟩
    have a := inCap hp hq h
    rw [show S (x,y) = (y,x) by ext <;> simp [S,place]]
    exact roof_mem (sub_nonneg.mpr hq.2.1) a.1 h.1.2.1
      (by rw [add_comm]; exact h.2) (by rw [add_comm y]; exact a.2.2.2)
  have h₃ := measureReal_mono h₂ (compact_tri _ _ _ |>.measure_lt_top.ne) (μ := volume)
  unfold S at h₃
  rw [volR_place,vol_roof (sub_nonneg.mpr hq.2.1)] at h₃
  norm_num [det] at h₃
  unfold mass
  constructor <;> linarith

lemma wedge_bound (hp : Support K p) (hq : Support (turn K) q) :
    2 * volume.real (wedge K) ≤ 1 + mass K := by
  let T := tri (0,0) (1,0) (0,1)
  have hs : wedge K ⊆ T ∪ cap K := by
    rintro ⟨x,y⟩ h
    rcases le_total (x+y) 1 with a|a
    · exact .inl (tri_mem (s := x) (t := y) h.2.1 h.2.2 a (by ext <;> simp [place]))
    · exact .inr ⟨h,a⟩
  have hfin : volume (T ∪ cap K) ≠ ⊤ :=
    (measure_union_lt_top (compact_tri _ _ _ |>.measure_lt_top)
      ((measure_mono (cap_roof hp hq)).trans_lt (compact_tri _ _ _ |>.measure_lt_top))).ne
  have h := (measureReal_mono hs hfin).trans (measureReal_union_le _ _)
  unfold T at h
  rw [vol_tri] at h
  norm_num [br,det] at h
  unfold mass
  linarith

private def tip (p : ℝ) := tri (p,1) ((999*p+1)/1000,999/1000) (999*p/1000,1)

private theorem tip_location (hp : 0 ≤ p) (hp' : p ≤ 1) {z : Pt} (h : z ∈ tip p) :
    z ∈ roof p ∧ p - 1/1000 ≤ z.1 ∧ 999/1000 ≤ z.2 := by
  obtain ⟨⟨s,t⟩,⟨hs,ht,hst⟩,rfl⟩ := h
  dsimp at hs ht hst
  refine ⟨tri_mem (s := t/1000) (t := 1-(s+t)/1000)
    (by linarith) (by linarith) (by linarith) (by ext <;> simp [place] <;> ring),?_,?_⟩
  · simp [place]
    nlinarith [mul_le_mul_of_nonneg_left hst hp]
  · simp [place]; linarith

lemma near_cap (H : Body K) (hp : Support K p) (hq : Support (turn K) q)
    (big : 49/100 ≤ p) (small : p - mass K ≤ 1/5000000)
    (small' : 1-q-mass K ≤ 1/5000000) : Corner K := by
  have exist : ∃ z ∈ cap K, p - 1/1000 ≤ z.1 ∧ 999/1000 ≤ z.2 := by
    by_contra! no
    have dj : Disjoint (cap K) (tip p) := by
      rw [disjoint_left]
      intro z hz ht
      have h := tip_location hp.1 hp.2.1 ht
      exact (no z hz h.2.1).not_ge h.2.2
    have hsub : cap K ∪ tip p ⊆ roof p := union_subset (cap_roof hp hq)
      (fun _ h => (tip_location hp.1 hp.2.1 h).1)
    have m := measureReal_mono hsub (μ := volume) (compact_tri _ _ _ |>.measure_lt_top.ne)
    have ct : IsCompact (tip p) := compact_tri _ _ _
    rw [measureReal_union dj ct.measurableSet H.cap.measure_lt_top.ne ct.measure_lt_top.ne,
      vol_roof hp.1,tip,vol_tri] at m
    have e : br (p,1) ((999*p+1)/1000,999/1000) (999*p/1000,1) = -(p/1000000) := by
      simp [br,det]; ring
    rw [e,abs_neg,abs_of_nonneg (by linarith : 0 ≤ p/1000000)] at m
    unfold mass at small
    linarith
  obtain ⟨z,hz,hx,hy⟩ := exist
  have a := inCap hp hq hz
  have hq' : q ≤ 1/400 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2/5 ≤ z.1 by linarith) hq.1, a.2.2.2]
  exact ⟨z,hz.1.1,by linarith [(cap_bounds hp hq).1],a.1,by linarith,a.2.1⟩
end Soifer
