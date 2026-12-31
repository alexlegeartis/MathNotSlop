import Grid
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Contracting
namespace Nandakumar
noncomputable section
open Set Metric
open scoped ENNReal BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p
lemma scalar_abs_diff (a b : ℝ) : |a|≤|b|+|a-b| := by
  calc
    _ = |b+(a-b)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
lemma hat_lipschitz (x y : P) (v : V) : |hat x v-hat y v|≤2*dist x y := by
  let D := dist x y
  have hd : 0≤D := dist_nonneg
  have Hx : |x.1-y.1|≤D := by
    dsimp [D]; rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have Hy : |x.2-y.2|≤D := by
    dsimp [D]; rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
  let M (z : P) := max |z.1-(v.1:ℝ)| (max |z.2-(v.2:ℝ)| |z.1-(v.1:ℝ)+(z.2-(v.2:ℝ))|)
  have HM (z w : P) (H1 : |z.1-w.1|≤D) (H2 : |z.2-w.2|≤D) : M z≤M w+2*D := by
    have Hx' := scalar_abs_diff (z.1-(v.1:ℝ)) (w.1-(v.1:ℝ))
    have Hy' := scalar_abs_diff (z.2-(v.2:ℝ)) (w.2-(v.2:ℝ))
    have Hz' := scalar_abs_diff (z.1-(v.1:ℝ)+(z.2-(v.2:ℝ))) (w.1-(v.1:ℝ)+(w.2-(v.2:ℝ)))
    rw [show z.1-(v.1:ℝ)-(w.1-(v.1:ℝ))=z.1-w.1 by ring] at Hx'
    rw [show z.2-(v.2:ℝ)-(w.2-(v.2:ℝ))=z.2-w.2 by ring] at Hy'
    rw [show z.1-(v.1:ℝ)+(z.2-(v.2:ℝ))-(w.1-(v.1:ℝ)+(w.2-(v.2:ℝ)))=(z.1-w.1)+(z.2-w.2) by ring] at Hz'
    have hsum := abs_add_le (z.1-w.1) (z.2-w.2)
    apply max_le
    · have hM : |w.1-(v.1:ℝ)|≤M w := le_max_left _ _
      linarith
    · apply max_le
      · have hM : |w.2-(v.2:ℝ)|≤M w := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      · have hM : |w.1-(v.1:ℝ)+(w.2-(v.2:ℝ))|≤M w := (le_max_right _ _).trans (le_max_right _ _)
        linarith
  have hxy := HM x y Hx Hy
  have hyx := HM y x (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
  change |max 0 (1-M x)-max 0 (1-M y)|≤2*D
  apply abs_le.mpr
  constructor
  · have H : max 0 (1-M y)≤max 0 (1-M x)+2*D := by
      apply max_le
      · linarith [le_max_left (0:ℝ) (1-M x)]
      · linarith [le_max_right (0:ℝ) (1-M x)]
    linarith
  · have H : max 0 (1-M x)≤max 0 (1-M y)+2*D := by
      apply max_le
      · linarith [le_max_left (0:ℝ) (1-M y)]
      · linarith [le_max_right (0:ℝ) (1-M y)]
    linarith

def interp (d : V→P) (x : P) : P := ∑ v∈vertexSet (chosenCell x),hat x v • d v
lemma interp_sum_superset (d : V→P) {x : P} {t : Tri} (hx : x∈Cell t)
    {s : Finset V} (hs : vertexSet t⊆s) :
    (∑ v∈vertexSet t,hat x v • d v) = ∑ v∈s,hat x v • d v := by
  apply Finset.sum_subset hs
  intro v hv hnot
  rw [hat_off_cell hx hnot,zero_smul]
lemma interp_on (d : V→P) {x : P} {t : Tri} (hx : x∈Cell t) :
    interp d x=∑ v∈vertexSet t,hat x v • d v := by
  unfold interp
  rw [interp_sum_superset d (chosen_mem x) (Finset.subset_union_left : vertexSet (chosenCell x)⊆vertexSet (chosenCell x)∪vertexSet t),
    interp_sum_superset d hx (Finset.subset_union_right : vertexSet t⊆vertexSet (chosenCell x)∪vertexSet t)]
lemma interp_bound (d : V→P) {C : ℝ} (hd : ∀ v,‖d v‖≤C) (x : P) :
    ‖interp d x‖≤C := by
  unfold interp
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v∈vertexSet (chosenCell x),hat x v*C := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hat_nonneg x v)]
      exact mul_le_mul_of_nonneg_left (hd v) (hat_nonneg x v)
    _ = _ := by rw [←Finset.sum_mul,hat_partition (chosen_mem x),one_mul]
lemma interp_dist (d : V→P) {C : ℝ} (hC : 0≤C) (hd : ∀ v,‖d v‖≤C) (x y : P) :
    dist (interp d x) (interp d y) ≤ 12*C*dist x y := by
  let S := vertexSet (chosenCell x) ∪ vertexSet (chosenCell y)
  have hc : S.card≤6 := by
    have H := Finset.card_union_le (vertexSet (chosenCell x)) (vertexSet (chosenCell y))
    rw [vertices_card,vertices_card] at H
    exact H
  rw [dist_eq_norm]
  unfold interp
  rw [interp_sum_superset d (chosen_mem x) (show vertexSet (chosenCell x)⊆S from Finset.subset_union_left),
    interp_sum_superset d (chosen_mem y) (show vertexSet (chosenCell y)⊆S from Finset.subset_union_right),
    ←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v∈S, 2*dist x y*C := by
      apply Finset.sum_le_sum
      intro v _
      rw [←sub_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hat_lipschitz x y v) (hd v) (norm_nonneg _) (by positivity)
    _ = (S.card:ℝ)*(2*dist x y*C) := by simp
    _ ≤ _ := by
      have hh : (S.card:ℝ)≤6 := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤2*dist x y*C by positivity)]
lemma gp_mem_lower (v : V) : gp v∈Cell (v,false) := by simp [gp,Cell]
lemma interp_vertex (d : V→P) (v : V) : interp d (gp v)=d v := by
  rw [interp_on d (gp_mem_lower v),show vertexSet (v,false)={v,v+e1,v+e2} by simp [vertexSet],
    sum_three _ (corner_ne1 v) (corner_ne2 v) (corner_ne12 v)]
  have H:=cell_hats_lower (gp_mem_lower v)
  simp [gp] at H
  unfold gp
  rw [H.1,H.2.1,H.2.2.1]
  simp

/-- Barycentric coordinates are unique on each original grid triangle. -/
lemma unique_weights {t : Tri} {x : P} (hx : x∈Cell t) (w : V→ℝ)
    (hs : (∑ v∈vertexSet t,w v)=1) (he : x=∑ v∈vertexSet t,w v • gp v) :
    ∀ v∈vertexSet t,hat x v=w v := by
  rcases t with ⟨a,b⟩
  cases b
  · have H := cell_hats_lower hx
    rw [show vertexSet (a,false)={a,a+e1,a+e2} by simp [vertexSet],sum_three _ (corner_ne1 a) (corner_ne2 a) (corner_ne12 a)] at hs he
    rw [gp_e1,gp_e2] at he
    have e1' := congrArg Prod.fst he
    have e2' := congrArg Prod.snd he
    simp [gp] at e1' e2'
    have hB : x.1-(a.1:ℝ)=w (a+e1) := by nlinarith [congrArg (fun r : ℝ=>r*(a.1:ℝ)) hs]
    have hC : x.2-(a.2:ℝ)=w (a+e2) := by nlinarith [congrArg (fun r : ℝ=>r*(a.2:ℝ)) hs]
    intro v hv
    simp [vertexSet] at hv
    rcases hv with rfl|rfl|rfl
    · rw [H.1]; linarith
    · exact H.2.1.trans hB
    · exact H.2.2.1.trans hC
  · have H := cell_hats_upper hx
    rw [show vertexSet (a,true)={a+e1+e2,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_top_ne1 a) (corner_top_ne2 a) (corner_ne12 a)] at hs he
    rw [gp_e12,gp_e1,gp_e2] at he
    have e1' := congrArg Prod.fst he
    have e2' := congrArg Prod.snd he
    simp [gp] at e1' e2'
    have hB : 1-(x.2-(a.2:ℝ))=w (a+e1) := by nlinarith [congrArg (fun r : ℝ=>r*(a.2:ℝ)) hs]
    have hC : 1-(x.1-(a.1:ℝ))=w (a+e2) := by nlinarith [congrArg (fun r : ℝ=>r*(a.1:ℝ)) hs]
    intro v hv
    simp [vertexSet] at hv
    rcases hv with rfl|rfl|rfl
    · rw [H.2.2.2]; linarith
    · exact H.2.1.trans hB
    · exact H.2.2.1.trans hC
def gridMap (d : V→P) (x : P) : P := x+interp d x
lemma gridMap_vertex (d : V→P) (v : V) : gridMap d (gp v)=gp v+d v := by simp [gridMap,interp_vertex]
lemma gridMap_bary (d : V→P) {t : Tri} {x : P} (hx : x∈Cell t) :
    gridMap d x=∑ v∈vertexSet t,hat x v • (gp v+d v) := by
  unfold gridMap
  rw [interp_on d hx]
  simp only [smul_add,Finset.sum_add_distrib,hat_reconstruct hx]
lemma gridMap_any_weights (d : V→P) {t : Tri} (w : V→ℝ)
    (hw : ∀ v∈vertexSet t,0≤w v) (hs : (∑ v∈vertexSet t,w v)=1) :
    gridMap d (∑ v∈vertexSet t,w v • gp v)=∑ v∈vertexSet t,w v • (gp v+d v) := by
  let x := ∑ v∈vertexSet t,w v • gp v
  have hx : x∈Cell t := by rw [cell_eq_hull]; exact ⟨w,hw,hs,rfl⟩
  rw [gridMap_bary d hx]
  apply Finset.sum_congr rfl
  intro v hv
  rw [unique_weights hx w hs rfl v hv]
lemma gridMap_face_weights (d : V→P) {t : Tri} {s : Finset V} (hst : s⊆vertexSet t) (w : V→ℝ)
    (hw : ∀ v∈s,0≤w v) (hs : (∑ v∈s,w v)=1) :
    gridMap d (∑ v∈s,w v • gp v)=∑ v∈s,w v • (gp v+d v) := by
  let w' := fun v=>if v∈s then w v else 0
  have hw' : ∀ v∈vertexSet t,0≤w' v := by intro v hv; by_cases h : v∈s <;> simp [w',h,hw]
  have hs' : ∑ v∈vertexSet t,w' v=1 := by
    rw [←Finset.sum_subset hst (fun v _ hv=>show w' v=0 from if_neg hv)]
    simpa [w'] using hs
  have H := gridMap_any_weights d w' hw' hs'
  rw [←Finset.sum_subset (f:=fun v=>w' v • gp v) hst (fun v _ hv=>by simp [w',hv]),
    ←Finset.sum_subset (f:=fun v=>w' v • (gp v+d v)) hst (fun v _ hv=>by simp [w',hv])] at H
  have H1 : (∑ v∈s,w' v • gp v) = ∑ v∈s,w v • gp v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [w',hv]
  have H2 : (∑ v∈s,w' v • (gp v+d v)) = ∑ v∈s,w v • (gp v+d v) := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [w',hv]
  rwa [H1,H2] at H
theorem gridMap_face_image (d : V→P) {t : Tri} {s : Finset V} (hst : s⊆vertexSet t) :
    gridMap d '' Hull gp s=Hull (fun v=>gp v+d v) s := by
  ext y
  constructor
  · rintro ⟨x,⟨w,hw,hs,rfl⟩,rfl⟩
    exact ⟨w,hw,hs,gridMap_face_weights d hst w hw hs⟩
  · rintro ⟨w,hw,hs,rfl⟩
    exact ⟨_,⟨w,hw,hs,rfl⟩,gridMap_face_weights d hst w hw hs⟩
end
end Nandakumar
#print axioms Nandakumar.interp_dist
#print axioms Nandakumar.gridMap_face_image
