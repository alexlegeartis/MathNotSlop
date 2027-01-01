import Rays
import Mathlib.Topology.MetricSpace.Lipschitz
namespace LowerAssouad
open Set
noncomputable section
attribute [local instance] Classical.propDecidable

theorem diff_exists {x y : Ray} (h : x≠y) : ∃ i, x.val i≠y.val i := by
  by_contra H
  apply h
  apply Subtype.ext
  funext i
  by_contra h'
  exact H ⟨i,h'⟩

/-- The length of the longest common prefix of distinct rays. -/
def lcp (x y : Ray) (h : x≠y) : ℕ := Nat.find (diff_exists h)

theorem lcp_diff {x y : Ray} (h : x≠y) : x.val (lcp x y h)≠y.val (lcp x y h) :=
  Nat.find_spec (diff_exists h)

theorem lcp_lt_eq {x y : Ray} (h : x≠y) {i : ℕ} (hi : i<lcp x y h) :
    x.val i=y.val i := by
  by_contra H
  exact Nat.find_min (diff_exists h) hi H

theorem lcp_comm {x y : Ray} (h : x≠y) :
    lcp x y h=lcp y x (Ne.symm h) := by
  apply le_antisymm
  · by_contra H
    exact lcp_diff (Ne.symm h) ((lcp_lt_eq h (lt_of_not_ge H)).symm)
  · by_contra H
    exact lcp_diff h ((lcp_lt_eq (Ne.symm h) (lt_of_not_ge H)).symm)

theorem lcp_prefix_iff {x y : Ray} (h : x≠y) (k : ℕ) :
    pref x.val k=pref y.val k ↔ k≤lcp x y h := by
  rw [prefix_congr]
  constructor
  · intro H
    by_contra hh
    exact lcp_diff h (H _ (lt_of_not_ge hh))
  · intro H i hi
    exact lcp_lt_eq h (hi.trans_le H)

def rayDist (x y : Ray) : ℝ := if h : x=y then 0 else scale (lcp x y h)

theorem rayDist_same (x : Ray) : rayDist x x=0 := by simp [rayDist]
theorem rayDist_ne {x y : Ray} (h : x≠y) : rayDist x y=scale (lcp x y h) := by simp [rayDist,h]
theorem rayDist_nonneg (x y : Ray) : 0≤rayDist x y := by
  by_cases h : x=y
  · simp [h,rayDist_same]
  · rw [rayDist_ne h]
    exact (scale_pos _).le

theorem rayDist_comm (x y : Ray) : rayDist x y=rayDist y x := by
  by_cases h : x=y
  · simp [h,rayDist_same]
  · rw [rayDist_ne h,rayDist_ne (Ne.symm h),lcp_comm h]

theorem rayDist_le_scale (x y : Ray) (k : ℕ) :
    rayDist x y≤scale k ↔ pref x.val k=pref y.val k := by
  by_cases h : x=y
  · simp [h,rayDist_same,(scale_pos k).le]
  · rw [rayDist_ne h,lcp_prefix_iff h]
    constructor
    · intro H
      by_contra H'
      exact (not_lt_of_ge H (scale_lt (lt_of_not_ge H'))).elim
    · exact scale_mono

theorem rayDist_lt_scale (x y : Ray) (k : ℕ) :
    rayDist x y<scale k ↔ pref x.val (k+1)=pref y.val (k+1) := by
  by_cases h : x=y
  · simp [h,rayDist_same,scale_pos]
  · rw [rayDist_ne h,lcp_prefix_iff h]
    constructor
    · intro H
      by_contra H'
      exact (not_lt_of_ge (scale_mono (by omega : lcp x y h≤k)) H).elim
    · intro H
      exact scale_lt (by omega)

theorem rayDist_ultra (x y z : Ray) : rayDist x z≤max (rayDist x y) (rayDist y z) := by
  by_cases hxz : x=z
  · rw [hxz,rayDist_same]
    exact (rayDist_nonneg z y).trans (le_max_left _ _)
  · by_contra h
    have H := lt_of_not_ge h
    rw [rayDist_ne hxz,max_lt_iff] at H
    have H1 := (rayDist_lt_scale x y _).mp H.1
    have H2 := (rayDist_lt_scale y z _).mp H.2
    have H3 := (lcp_prefix_iff hxz _).mp (H1.trans H2)
    omega

instance : MetricSpace Ray where
  dist := rayDist
  dist_self := rayDist_same
  dist_comm := rayDist_comm
  dist_triangle x y z := (rayDist_ultra x y z).trans (max_le (le_add_of_nonneg_right (rayDist_nonneg y z)) (le_add_of_nonneg_left (rayDist_nonneg x y)))
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hn
    change rayDist x y=0 at h
    rw [rayDist_ne hn] at h
    exact (scale_nonzero _) h

theorem ultra_dist (x y z : Ray) : dist x z≤max (dist x y) (dist y z) :=
  rayDist_ultra x y z

theorem dist_le_scale_iff (x y : Ray) (k : ℕ) :
    dist x y≤scale k ↔ pref x.val k=pref y.val k :=
  rayDist_le_scale x y k

theorem dist_lt_scale_iff (x y : Ray) (k : ℕ) :
    dist x y<scale k ↔ pref x.val (k+1)=pref y.val (k+1) :=
  rayDist_lt_scale x y k

theorem biLip (x y : Ray) : dist x y/5≤dist (encode x) (encode y) ∧
    dist (encode x) (encode y)≤dist x y := by
  by_cases h : x=y
  · simp [h]
  · let k := lcp x y h
    have hEq : pref x.val k=pref y.val k :=
      (lcp_prefix_iff h k).mpr le_rfl
    have hNe : pref x.val (k+1)≠pref y.val (k+1) := by
      intro H
      have HH := (lcp_prefix_iff h _).mp H
      dsimp [k] at HH
      omega
    have hx := code_mem_interval x.val k
    have hy := code_mem_interval y.val k
    have hx' : encode x∈cyl (pref x.val k) := hx
    have hy' : encode y∈cyl (pref x.val k) := by rw [hEq]; exact hy
    have H := cyl_diam hx' hy'
    have H' := cyl_sep (by simp : (pref x.val (k+1)).length=(pref y.val (k+1)).length) hNe
      (show encode x∈cyl (pref x.val (k+1)) from code_mem_interval _ _)
      (show encode y∈cyl (pref y.val (k+1)) from code_mem_interval _ _)
    rw [prefix_length] at H H'
    change rayDist x y/5≤_ ∧ _≤rayDist x y
    rw [rayDist_ne h,← scale_succ]
    exact ⟨H',H⟩

theorem encode_lip : LipschitzWith 1 encode :=
  LipschitzWith.of_dist_le_mul (fun x y => by simpa using (biLip x y).2)

theorem decode_lip : LipschitzWith 5 decode := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H := (biLip (decode x) (decode y)).1
  rw [encode_decode,encode_decode] at H
  change dist (decode x) (decode y)≤5*dist x y
  linarith

def codingHomeo : Ray ≃ₜ F where
  toEquiv := codingEquiv
  continuous_toFun := encode_lip.continuous
  continuous_invFun := decode_lip.continuous

instance : CompactSpace F := isCompact_iff_compactSpace.mp F_compact

theorem ray_compact : IsCompact (univ : Set Ray) := by
  have H := isCompact_univ.image decode_lip.continuous
  have hs : decode '' (univ : Set F)=univ := by
    ext x
    simp only [Set.mem_image,Set.mem_univ,true_and,iff_true]
    exact ⟨encode x,decode_encode x⟩
  rw [hs] at H
  exact H

instance : CompactSpace Ray := ⟨ray_compact⟩
theorem ray_complete : CompleteSpace Ray := inferInstance

theorem ray_diam : Metric.diam (univ : Set Ray)=1 := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x hx y hy
    have H := (dist_le_scale_iff x y 0).mpr (by simp [pref])
    simpa [scale] using H
  · have h0 : valid root [0] := by simp [valid,root,children]
    have h1 : valid root [1] := by simp [valid,root,children]
    obtain ⟨x,hx⟩ := cyl_nonempty h0
    obtain ⟨y,hy⟩ := cyl_nonempty h1
    have hpx : pref (decode x).val 1=[0] := by
      change pref (digitAt x) 1=[0]
      rw [prefix_digitAt]
      exact unique_word x (by simp) (wordAt_spec x 1).2 hx
    have hpy : pref (decode y).val 1=[1] := by
      change pref (digitAt y) 1=[1]
      rw [prefix_digitAt]
      exact unique_word y (by simp) (wordAt_spec y 1).2 hy
    have h : ¬dist (decode x) (decode y)<scale 0 := by
      intro H
      have H' := (dist_lt_scale_iff _ _ 0).mp H
      rw [hpx,hpy] at H'
      exact (by decide : ([0]:Word)≠[1]) H'
    have h' := le_of_not_gt h
    rw [scale_zero] at h'
    exact h'.trans (Metric.dist_le_diam_of_mem ray_compact.isBounded (mem_univ _) (mem_univ _))

#print axioms biLip
#print axioms ray_diam
#print axioms codingHomeo
#print axioms ray_complete
end
end LowerAssouad
