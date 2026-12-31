import Operations
import Marker
import Contract
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.LocallyFinite
noncomputable section
set_option maxHeartbeats 300000
open Set Function Filter
open scoped Topology
namespace BCZ

def unitMarker {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) : Code := ⟨n,hn,markerPD a⟩
def markerGH {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) : GH := mkGH (unitMarker a n hn)

theorem marker_diff_le {d n:ℕ} (a b:Cube d) (x y:Fin n) :
    |markLen a x y-markLen b x y|≤dist a b := by
  unfold markLen
  by_cases he:x=y
  · simp [he,dist_nonneg]
  rw [if_neg he,if_neg he]
  split
  · simp [dist_nonneg]
  · split
    · rename_i h
      unfold coordLen
      have hh : (10*((d:ℝ)+1))≥1 := by linarith [show (0:ℝ)≤d by positivity]
      have hp : (10*((d:ℝ)+1))>0 := by positivity
      have h' : (1+(2*((((max x.val y.val-1):ℕ):ℝ)+1)+a.val ⟨max x.val y.val-1,by omega⟩)/(10*((d:ℝ)+1))) -
          (1+(2*((((max x.val y.val-1):ℕ):ℝ)+1)+b.val ⟨max x.val y.val-1,by omega⟩)/(10*((d:ℝ)+1))) =
        (a.val ⟨max x.val y.val-1,by omega⟩-b.val ⟨max x.val y.val-1,by omega⟩)/(10*((d:ℝ)+1)) := by ring
      rw [h',abs_div,abs_of_nonneg hp.le]
      have hdist : |a.val ⟨max x.val y.val-1,by omega⟩-b.val ⟨max x.val y.val-1,by omega⟩|≤dist a b :=
        dist_le_pi_dist a.val b.val _
      apply (div_le_iff₀ hp).mpr
      exact hdist.trans (le_mul_of_one_le_right dist_nonneg hh)
    · simp [dist_nonneg]

theorem marker_map_bound {d:ℕ} (a b:Cube d) (n:ℕ) (hn:0<n) :
    dist (markerGH a n hn) (markerGH b n hn)≤dist a b/2 := by
  unfold markerGH; rw [mkGH_dist]
  have H := rawGH_le (X:=unitMarker a n hn) (Y:=unitMarker b n hn) (Corr.graph id surjective_id)
  apply H.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Corr.dis_graph_le
  exact marker_diff_le a b

theorem marker_continuous {d:ℕ} (n:ℕ) (hn:0<n) : Continuous (fun a:Cube d=>markerGH a n hn) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  norm_num
  linarith [marker_map_bound a b n hn,dist_nonneg (x:=a) (y:=b)]

theorem marker_one_dist {d:ℕ} (a:Cube d) (n:ℕ) (hn:0<n) (s:ℝ) (hs:0≤s) :
    dist (ghScale s hs (markerGH a n hn)) oneGH ≤ 3*s/4 := by
  unfold markerGH oneGH
  rw [ghScale_mk,mkGH_dist]
  let f : Fin n→Fin point.n := fun _=>0
  have hf : Surjective f := fun b=>⟨⟨0,hn⟩,Subsingleton.elim _ _⟩
  have H := rawGH_le (X:=(unitMarker a n hn).scale s hs) (Y:=point) (Corr.graph f hf)
  apply H.trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply Corr.dis_graph_le
  intro x y
  change |s*markLen a x y-0|≤_
  rw [sub_zero,abs_of_nonneg (mul_nonneg hs (markLen_nonneg a _ _))]
  have hh := mul_le_mul_of_nonneg_left (marker_diam_bound a x y) hs
  change _≤s*(3/2) at hh
  exact hh.trans (by ring_nf; rfl)

-- The two marker weights in each band are nonnegative and sum to t.
def node (j:ℕ) : ℝ := (1/2)^(j+1)
theorem node_pos (j:ℕ) : 0<node j := by unfold node; positivity
theorem node_zero : node 0=1/2 := by norm_num [node]
theorem node_succ (j:ℕ) : node (j+1)=node j/2 := by
  unfold node; rw [show j+1+1=j+1+1 by rfl,pow_succ]; ring
theorem node_lt (j:ℕ) : node (j+1)<node j := by
  rw [node_succ]; linarith [node_pos j]
theorem nodes_strict : StrictAnti node := strictAnti_nat_of_succ_lt node_lt
theorem node_le_half (j:ℕ) : node j≤1/2 := by rw [← node_zero]; exact nodes_strict.antitone (Nat.zero_le _)

theorem exists_band (t:ℝ) (ht:0<t) (ht2:t≤1/2) :
    ∃ j,node (j+1)≤t∧t≤node j := by
  have H : Tendsto node atTop (𝓝 0) := by
    have H' := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (show (1:ℝ)/2<1 by norm_num)
    have H'' := H'.mul_const (1/2:ℝ)
    change Tendsto (fun j:ℕ=>(1/2:ℝ)^(j+1)) atTop (𝓝 0)
    simpa only [pow_succ,zero_mul] using H''
  have hev : ∀ᶠ j in atTop,node j<t := H.eventually (gt_mem_nhds ht)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  have hex : ∃ j:ℕ,node (j+1)≤t := ⟨N,(hN _ (Nat.le_succ N)).le⟩
  let j := Nat.find hex
  have hj : node (j+1)≤t := Nat.find_spec hex
  refine ⟨j,hj,?_⟩
  cases h:j with
  | zero => rw [node_zero]; exact ht2
  | succ k =>
    have hk : k<j := by omega
    have H := Nat.find_min hex hk
    exact (not_le.mp (by simpa [h] using H)).le

def HalfTime := Set.Icc (0:ℝ) (1/2)
def band (t:HalfTime) (ht:0<t.val) : ℕ := Classical.choose (exists_band t.val ht t.property.2)
theorem band_spec (t:HalfTime) (ht:0<t.val) : node (band t ht+1)≤t.val ∧ t.val≤node (band t ht) :=
  Classical.choose_spec (exists_band t.val ht t.property.2)

-- Formula valid for all t; outside its own band the coefficients are clipped.
def combo {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (j:ℕ) (Y:GH) (a:Cube d) (t:ℝ) : GH :=
  ghProd (ghProd Y (ghScale (max 0 (2*t-node j)) (le_max_left _ _) (markerGH a (n j) (hn j))))
    (ghScale (max 0 (node j-t)) (le_max_left _ _) (markerGH a (n (j+1)) (hn (j+1))))

def paint {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (Y:GH) (a:Cube d) (t:HalfTime) : GH :=
  if h:0<t.val then combo n hn (band t h) Y a t.val else Y

theorem combo_node {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (j:ℕ) (Y:GH) (a:Cube d) :
    combo n hn j Y a (node j)=ghProd Y (ghScale (node j) (node_pos j).le (markerGH a (n j) (hn j))) := by
  unfold combo
  have h : 2*node j-node j=node j := by ring
  simp only [h,sub_self,max_self,max_eq_right (node_pos j).le,ghScale_zero,ghProd_one]
theorem combo_succ_node {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (j:ℕ) (Y:GH) (a:Cube d) :
    combo n hn j Y a (node (j+1))=ghProd Y (ghScale (node (j+1)) (node_pos (j+1)).le (markerGH a (n (j+1)) (hn (j+1)))) := by
  unfold combo
  have h : 2*node (j+1)-node j=0 := by rw [node_succ]; ring
  have h' : node j-node (j+1)=node (j+1) := by rw [node_succ]; ring
  simp only [h,h',max_self,max_eq_right (node_pos (j+1)).le,ghScale_zero,ghProd_one]

theorem band_overlap {t:ℝ} {i j:ℕ} (hi:node (i+1)≤t∧t≤node i)
    (hj:node (j+1)≤t∧t≤node j) : i=j∨i+1=j∧t=node j∨j+1=i∧t=node i := by
  by_cases he:i=j
  · exact Or.inl he
  · rcases lt_or_gt_of_ne he with hh|hh
    · right; left
      have hle : i+1≤j := by omega
      have hn : j ≤ i+1 := by
        by_contra h
        have H := nodes_strict (show i+1 < j by omega)
        linarith [hi.1,hj.2]
      have he : i+1=j := by omega
      rw [he] at hi
      exact ⟨he,le_antisymm hj.2 hi.1⟩
    · right; right
      have hle : j+1 ≤ i := by omega
      have hn : i ≤ j+1 := by
        by_contra h
        have H := nodes_strict (show j+1 < i by omega)
        linarith [hj.1,hi.2]
      have he : j+1=i := by omega
      rw [he] at hj
      exact ⟨he,le_antisymm hi.2 hj.1⟩

theorem paint_band {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (Y:GH) (a:Cube d) (t:HalfTime)
    (j:ℕ) (hj:node (j+1)≤t.val∧t.val≤node j) :
    paint n hn Y a t=combo n hn j Y a t.val := by
  have hp : 0<t.val := (node_pos _).trans_le hj.1
  unfold paint; rw [dif_pos hp]
  let i := band t hp
  have hi : node (i+1)≤t.val ∧ t.val≤node i := band_spec t hp
  change combo n hn i Y a t.val=_
  rcases band_overlap hi hj with he|⟨he,h⟩|⟨he,h⟩
  · rw [he]
  · subst j; rw [h,combo_succ_node,combo_node]
  · rw [h,← he,combo_node,combo_succ_node]

theorem combo_close {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (Y:GH) (a:Cube d) (t:ℝ)
    (j:ℕ) (hj:node (j+1)≤t∧t≤node j) :
    dist (combo n hn j Y a t) Y≤3*t/4 := by
  let s := max 0 (2*t-node j)
  let u := max 0 (node j-t)
  have hs : s=2*t-node j := max_eq_right (by rw [node_succ] at hj; linarith [hj.1])
  have hu : u=node j-t := max_eq_right (by linarith [hj.2])
  let A := ghScale s (le_max_left _ _) (markerGH a (n j) (hn j))
  let B := ghScale u (le_max_left _ _) (markerGH a (n (j+1)) (hn (j+1)))
  have H := ghProd_bound (ghProd Y A) (ghProd Y oneGH) B oneGH
  have H' := ghProd_bound Y Y A oneGH
  have hA := marker_one_dist a (n j) (hn j) s (le_max_left _ _)
  have hB := marker_one_dist a (n (j+1)) (hn (j+1)) u (le_max_left _ _)
  change dist (ghProd (ghProd Y A) B) Y≤_
  simp only [ghProd_one,dist_self,zero_add] at H H'
  linarith

theorem paint_close {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (Y:GH) (a:Cube d) (t:HalfTime) :
    dist (paint n hn Y a t) Y≤3*t.val/4 := by
  by_cases h:0<t.val
  · rw [paint_band n hn Y a t _ (band_spec t h)]
    exact combo_close n hn Y a t.val _ (band_spec t h)
  · unfold paint; rw [dif_neg h,dist_self]
    linarith [t.property.1]

end BCZ
