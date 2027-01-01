import Metric
import Mathlib.Topology.Connected.LocallyConnected
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

def ancestor (x y : Raw) : Ht := ⟨meet x y,meet_nonneg _ _,(meet_left _ _).trans (ht_le_one _)⟩
lemma ancestor_left (x y : Raw) : ancestor x y≤x.2 := meet_left _ _
lemma ancestor_right (x y : Raw) : ancestor x y≤y.2 := meet_right _ _
lemma ancestor_eq (x y : Raw) : q x.1 (ancestor x y)=q y.1 (ancestor x y) :=
  q_eq_iff.mpr ⟨rfl,(shared_iff (ancestor x y).2.2).mp (meet_shared _ _)⟩

def segment (x y : Raw) : Set D :=
  q x.1 '' Icc (ancestor x y) x.2 ∪ q y.1 '' Icc (ancestor x y) y.2
lemma segment_left (x y : Raw) : qr x ∈ segment x y :=
  Or.inl ⟨x.2,⟨ancestor_left _ _,le_rfl⟩,rfl⟩
lemma segment_right (x y : Raw) : qr y ∈ segment x y :=
  Or.inr ⟨y.2,⟨ancestor_right _ _,le_rfl⟩,rfl⟩
lemma segment_connected (x y : Raw) : IsPreconnected (segment x y) := by
  apply IsPreconnected.union (q x.1 (ancestor x y))
  · exact ⟨_,⟨le_rfl,ancestor_left _ _⟩,rfl⟩
  · exact ⟨_,⟨le_rfl,ancestor_right _ _⟩,(ancestor_eq _ _).symm⟩
  · exact isPreconnected_Icc.image _ (radial_cont _).continuousOn
  · exact isPreconnected_Icc.image _ (radial_cont _).continuousOn

lemma segment_dist (x y : Raw) (z : D) (hz : z∈segment x y) :
    dist z (qr x)≤dist (qr y) (qr x) := by
  have Hx := meet_left x y
  have Hy := meet_right x y
  rw [dist_comm (qr y) (qr x),dist_qr,rawDist]
  rcases hz with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · change dist (q x.1 v) (q x.1 x.2)≤_
    have hv₂ : (v:ℝ)≤(x.2:ℝ) := hv.2
    rw [radial_dist,abs_of_nonpos (sub_nonpos.mpr hv₂)]
    have h₀ : meet x y≤(v:ℝ) := hv.1
    change meet x y≤(x.2:ℝ) at Hx
    change meet x y≤(y.2:ℝ) at Hy
    change -((v:ℝ)-(x.2:ℝ))≤(x.2:ℝ)+(y.2:ℝ)-2*meet x y
    linarith
  · have H := dist_triangle (q y.1 v) (q y.1 (ancestor x y)) (q x.1 x.2)
    have hv₁ : (ancestor x y:ℝ)≤(v:ℝ) := hv.1
    have hxa : (ancestor x y:ℝ)≤(x.2:ℝ) := Hx
    rw [radial_dist,abs_of_nonneg (sub_nonneg.mpr hv₁),← ancestor_eq,radial_dist,
      abs_of_nonpos (sub_nonpos.mpr hxa)] at H
    have h₀ : (v:ℝ)≤(y.2:ℝ) := hv.2
    change dist (q y.1 v) (q x.1 x.2)≤(v:ℝ)-meet x y+ -(meet x y-(x.2:ℝ)) at H
    change dist (q y.1 v) (q x.1 x.2)≤(x.2:ℝ)+(y.2:ℝ)-2*meet x y
    linarith

lemma ball_connected (x : D) (r : ℝ) : IsPreconnected (Metric.ball x r) := by
  apply isPreconnected_of_forall x
  intro y hy
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y
  refine ⟨segment a b,fun z hz=>?_,segment_left _ _,segment_right _ _,segment_connected _ _⟩
  exact lt_of_le_of_lt (segment_dist _ _ _ hz) hy

instance nonemptyD : Nonempty D := ⟨root⟩
instance preconnectedD : PreconnectedSpace D := by
  constructor
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y
  exact ⟨segment a b,subset_univ _,segment_left _ _,segment_right _ _,segment_connected _ _⟩

instance connectedD : ConnectedSpace D where
  toPreconnectedSpace := preconnectedD
  toNonempty := nonemptyD

instance locallyConnectedD : LocallyConnectedSpace D := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨Metric.ball x r,Metric.ball_mem_nhds _ hr,ball_connected _ _,hB⟩

#print axioms connectedD
#print axioms locallyConnectedD
end
end ISMean
