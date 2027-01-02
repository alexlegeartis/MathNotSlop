import Functional
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
namespace GreedyCut
open Set Finset
noncomputable section
variable {n : ℕ} {v : Fin n → Pt}
lemma edge_segment (i : Fin n) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    edge v i s ∈ segment ℝ (v i) (v (next i)) := by
  refine ⟨1-s,s,sub_nonneg.mpr hs.2,hs.1,by ring,?_⟩
  ext <;> simp [edge,mix]
lemma vertex_region (i : Fin n) : v i ∈ region v := subset_convexHull ℝ _ ⟨i,rfl⟩
lemma face_weights (f : Pt →L[ℝ] ℝ) {z : Pt} (hz : z ∈ region v)
    (hf : ∀ i, f (v i) ≤ f z) :
    ∃ i : Fin n, f (v i)=f z ∧ z ∈ convexHull ℝ (v '' {k | f (v k)=f z}) := by
  classical
  obtain ⟨ι,_,w,p,hw,hs,hp,hz'⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose k hk using hp
  have E : (∑ j, w j * (f z - f (v (k j)))) = 0 := by
    have H := congrArg f hz'
    simp only [map_sum,map_smul,smul_eq_mul] at H
    simp_rw [hk,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul,H,sub_self]
  have hpos (j : ι) : 0 ≤ w j * (f z - f (v (k j))) := mul_nonneg (hw j) (sub_nonneg.mpr (hf _))
  have he (j : ι) (h : w j ≠ 0) : f (v (k j)) = f z := by
    have q := Finset.single_le_sum (fun j _=>hpos j) (mem_univ j)
    rw [E] at q
    have H := le_antisymm q (hpos j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h)).symm
  have ex : ∃ j, w j ≠ 0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨j,hj⟩ := ex
  refine ⟨k j,he j hj,?_⟩
  let q : ι → Pt := fun i=>if w i=0 then v (k j) else p i
  apply mem_convexHull_of_exists_fintype w q hw hs
  · intro l
    by_cases h : w l=0
    · exact ⟨k j,he j hj,by simp [q,h]⟩
    · exact ⟨k l,he l h,by simp [q,h,hk]⟩
  · rw [←hz']; apply Finset.sum_congr rfl
    intro l _
    by_cases h : w l=0 <;> simp [q,h]
lemma no_three_on_face (h : cyclicCCW v) (f : Pt →L[ℝ] ℝ) (hf : f ≠ 0)
    {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (e : f (v i)=f (v j)) (e' : f (v i)=f (v k)) : False := by
  obtain ⟨c,hc,F⟩ := functional_line f e (h.2.1.ne ij) hf
  have z := F (v k)
  rw [←e',sub_self] at z
  have H := (mul_eq_zero.mp z.symm).resolve_left hc
  by_cases cyc : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
  · exact (ne_of_gt (orientS h i j k cyc)) H
  · have H' : side (v i) (v k) (v j)= -side (v i) (v j) (v k) := by simp [side,det]; ring
    rw [H,neg_zero] at H'
    exact (ne_of_gt (orientS h i k j (by omega))) H'
lemma adjacent_face (h : cyclicCCW v) (f : Pt →L[ℝ] ℝ) (hf : f≠0)
    {i j : Fin n} (ij : i<j) (he : f (v i)=f (v j)) (hm : ∀ k, f (v k)≤f (v i)) :
    next i=j ∨ next j=i := by
  by_contra! hn
  obtain ⟨c,hc,F⟩ := functional_line f he (h.2.1.ne ij.ne) hf
  have ni := nxt i
  have nj := nxt j
  have hK : i < next i ∧ next i < j := by omega
  have hL : (i < j ∧ j < next j) ∨ (next j < i ∧ i < j) := by omega
  have hnK : 0 < side (v i) (v (next i)) (v j) := orientS h _ _ _ (Or.inl hK)
  have hnK' : side (v i) (v j) (v (next i)) = -side (v i) (v (next i)) (v j) := by simp [side,det]; ring
  have hpL : 0 < side (v i) (v j) (v (next j)) := orientS h _ _ _ (by rcases hL with p|p; exact Or.inl p; exact Or.inr (Or.inr p))
  rcases lt_or_gt_of_ne hc with hc|hc
  · have H := F (v (next i))
    rw [hnK'] at H
    have P := mul_pos_of_neg_of_neg hc (neg_neg_of_pos hnK)
    linarith [hm (next i)]
  · have H := F (v (next j))
    linarith [hm (next j),mul_pos hc hpL]
lemma boundary_coverage (h : cyclicCCW v) (hb : bodyR (region v))
    {z : Pt} (hz : z ∈ frontier (region v)) :
    ∃ i s, s ∈ Icc (0:ℝ) 1 ∧ z = edge v i s := by
  classical
  have hz' : z∈region v := hb.1.isClosed.frontier_subset hz
  have hn : z∉interior (region v) := hz.2
  obtain ⟨f,hf,H⟩ := geometric_hahn_banach_of_nonempty_interior_point hb.2.1 hn hb.2.2
  obtain ⟨i,hi,hz''⟩ := face_weights f hz' (fun k=>H _ (vertex_region k))
  by_cases hh : ∃ j, i ≠ j ∧ f (v j)=f z
  · obtain ⟨j,ij,hj⟩ := hh
    have pair : ∀ k, f (v k)=f z → k=i ∨ k=j := by
      intro k hk
      by_contra! N
      exact no_three_on_face h f hf ij N.1.symm N.2.symm (hi.trans hj.symm) (hi.trans hk.symm)
    have ad : next i=j ∨ next j=i := by
      rcases lt_or_gt_of_ne ij with e|e
      · exact adjacent_face h f hf e (hi.trans hj.symm) (fun k=>hi ▸ H _ (vertex_region k))
      · exact (adjacent_face h f hf e (hj.trans hi.symm) (fun k=>hj ▸ H _ (vertex_region k))).symm
    have seg : z ∈ segment ℝ (v i) (v j) := by
      apply convexHull_min _ (convex_segment _ _) hz''
      rintro y ⟨k,hk,rfl⟩
      rcases pair k hk with rfl|rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have aux (k : Fin n) {x : Pt} (hx : x∈segment ℝ (v k) (v (next k))) :
        ∃ s ∈ Icc (0:ℝ) 1, x = edge v k s := by
      obtain ⟨a,b,ha,hb,e,rfl⟩ := hx
      refine ⟨b,⟨hb,by linarith⟩,?_⟩
      have ea : a=1-b := by linarith
      subst a
      ext <;> simp [edge,mix]
    rcases ad with ad|ad
    · obtain ⟨s,hs,he⟩:=aux i (by rwa [ad]); exact ⟨i,s,hs,he⟩
    · have hseg : z∈segment ℝ (v j) (v (next j)) := by rwa [ad,segment_symm]
      obtain ⟨s,hs,he⟩:=aux j hseg; exact ⟨j,s,hs,he⟩
  · push_neg at hh
    have E : z∈({v i}:Set Pt) := by
      apply convexHull_min _ (convex_singleton _) hz''
      rintro y ⟨k,hk,rfl⟩
      have e : k=i := by by_contra hn; exact hh k (Ne.symm hn) hk
      simp [e]
    exact ⟨i,0,by norm_num,by simpa [edge_zero] using E⟩
end
end GreedyCut
