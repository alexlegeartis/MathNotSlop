import Grid
namespace Nandakumar
noncomputable section
open Set Metric
local instance (p : Prop) : Decidable p := Classical.propDecidable p
lemma vertex_adj {t : Tri} {u v : V} (hu : u∈vertexSet t) (hv : v∈vertexSet t) (hne : u≠v) : Adj u v := by
  rcases t with ⟨⟨i,j⟩,b⟩
  rcases u with ⟨u1,u2⟩
  rcases v with ⟨v1,v2⟩
  cases b <;> simp [vertexSet,e1,e2] at hu hv hne <;>
    simp [adj_cases,e1,e2,e3] <;> omega

lemma horizontal_faces (v : V) :
    {t : Tri | v∈vertexSet t ∧ v+e1∈vertexSet t} = {(v,false),(v-e2,true)} := by
  rcases v with ⟨i,j⟩
  ext t
  rcases t with ⟨⟨k,l⟩,b⟩
  cases b <;> simp [vertexSet,e1,e2] <;> omega
lemma vertical_faces (v : V) :
    {t : Tri | v∈vertexSet t ∧ v+e2∈vertexSet t} = {(v,false),(v-e1,true)} := by
  rcases v with ⟨i,j⟩
  ext t
  rcases t with ⟨⟨k,l⟩,b⟩
  cases b <;> simp [vertexSet,e1,e2] <;> omega
lemma diagonal_faces (v : V) :
    {t : Tri | v∈vertexSet t ∧ v+e3∈vertexSet t} = {(v-e2,false),(v-e2,true)} := by
  rcases v with ⟨i,j⟩
  ext t
  rcases t with ⟨⟨k,l⟩,b⟩
  cases b <;> simp [vertexSet,e1,e2,e3] <;> omega

theorem each_edge_two {u v : V} (h : Adj u v) :
    ∃ t s : Tri,t≠s ∧ {q : Tri | u∈vertexSet q ∧ v∈vertexSet q}={t,s} := by
  rw [adj_cases] at h
  rcases h with (h|h)|(h|h)|(h|h) <;> subst u
  · exact ⟨(v,false),(v-e2,true),by simp,by simpa [and_comm] using horizontal_faces v⟩
  · have H := horizontal_faces (v-e1)
    rw [sub_add_cancel] at H
    exact ⟨(v-e1,false),(v-e1-e2,true),by simp,H⟩
  · exact ⟨(v,false),(v-e1,true),by simp,by simpa [and_comm] using vertical_faces v⟩
  · have H := vertical_faces (v-e2)
    rw [sub_add_cancel] at H
    exact ⟨(v-e2,false),(v-e2-e1,true),by simp,H⟩
  · exact ⟨(v-e2,false),(v-e2,true),by simp,by simpa [and_comm] using diagonal_faces v⟩
  · have H := diagonal_faces (v-e3)
    rw [sub_add_cancel] at H
    exact ⟨(v-e3-e2,false),(v-e3-e2,true),by simp,H⟩

lemma vertex_coords {t : Tri} {v : V} (h : v∈vertexSet t) :
    t.1.1≤v.1 ∧ v.1≤t.1.1+1 ∧ t.1.2≤v.2 ∧ v.2≤t.1.2+1 := by
  rcases t with ⟨⟨i,j⟩,b⟩
  rcases v with ⟨k,l⟩
  cases b <;> simp [vertexSet,e1,e2] at h <;> simp <;> omega
lemma min_x_vertex (t : Tri) : t.1+e2∈vertexSet t ∧ (t.1+e2).1=t.1.1 := by
  rcases t with ⟨v,b⟩
  cases b <;> simp [vertexSet,e2]
lemma min_y_vertex (t : Tri) : t.1+e1∈vertexSet t ∧ (t.1+e1).2=t.1.2 := by
  rcases t with ⟨v,b⟩
  cases b <;> simp [vertexSet,e1]
lemma vertexSet_inj : Function.Injective vertexSet := by
  intro t s h
  have H1 := (vertex_coords (t:=s) (show t.1+e2∈vertexSet s by rw [←h]; exact (min_x_vertex t).1)).1
  have H2 := (vertex_coords (t:=t) (show s.1+e2∈vertexSet t by rw [h]; exact (min_x_vertex s).1)).1
  have H3 := (vertex_coords (t:=s) (show t.1+e1∈vertexSet s by rw [←h]; exact (min_y_vertex t).1)).2.2.1
  have H4 := (vertex_coords (t:=t) (show s.1+e1∈vertexSet t by rw [h]; exact (min_y_vertex s).1)).2.2.1
  rw [(min_x_vertex t).2] at H1; rw [(min_x_vertex s).2] at H2
  rw [(min_y_vertex t).2] at H3; rw [(min_y_vertex s).2] at H4
  have he : t.1=s.1 := Prod.ext (le_antisymm H2 H1) (le_antisymm H4 H3)
  rcases t with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  change a=c at he
  subst c
  cases b <;> cases d
  · rfl
  · have H : a∈vertexSet (a,false) := by simp [vertexSet]
    rw [h] at H
    rcases a with ⟨i,j⟩
    simp [vertexSet,e1,e2] at H
  · have H : a∈vertexSet (a,false) := by simp [vertexSet]
    rw [←h] at H
    rcases a with ⟨i,j⟩
    simp [vertexSet,e1,e2] at H
  · rfl
lemma common_face_card {t s : Tri} (h : t≠s) :
    (vertexSet t∩vertexSet s).card≤2 := by
  have H1 : vertexSet t∩vertexSet s⊆vertexSet t := Finset.inter_subset_left
  have H2 : vertexSet t∩vertexSet s⊆vertexSet s := Finset.inter_subset_right
  have Hcard := Finset.card_le_card H1
  have ht := vertices_card t
  have hs := vertices_card s
  by_contra hn
  have he : (vertexSet t∩vertexSet s).card=3 := by omega
  have HT := Finset.eq_of_subset_of_card_le H1 (by omega)
  have HS := Finset.eq_of_subset_of_card_le H2 (by omega)
  exact h (vertexSet_inj (HT.symm.trans HS))

/-- A ball of radius one meets only finitely many original triangular cells. -/
theorem cell_locally_finite (z : P) : {t : Tri | (Cell t∩ball z 1).Nonempty}.Finite := by
  let A : Finset ℤ := Finset.Icc (⌊z.1⌋-2) (⌊z.1⌋+2)
  let B : Finset ℤ := Finset.Icc (⌊z.2⌋-2) (⌊z.2⌋+2)
  apply (((A.product B).product (Finset.univ : Finset Bool)).finite_toSet).subset
  intro t ht
  obtain ⟨x,hx,hball⟩ := ht
  have H := cell_box hx
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at hball
  have h1 := abs_lt.mp hball.1
  have h2 := abs_lt.mp hball.2
  have f1 := Int.floor_le z.1; have f2 := Int.lt_floor_add_one z.1
  have g1 := Int.floor_le z.2; have g2 := Int.lt_floor_add_one z.2
  have E1 : (⌊z.1⌋:ℝ)-2≤(t.1.1:ℝ) := by linarith [H.2.1,h1.1]
  have E2 : (t.1.1:ℝ)≤(⌊z.1⌋:ℝ)+2 := by linarith [H.1,h1.2]
  have E3 : (⌊z.2⌋:ℝ)-2≤(t.1.2:ℝ) := by linarith [H.2.2.2,h2.1]
  have E4 : (t.1.2:ℝ)≤(⌊z.2⌋:ℝ)+2 := by linarith [H.2.2.1,h2.2]
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast E1,by exact_mod_cast E2⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast E3,by exact_mod_cast E4⟩⟩,Finset.mem_univ _⟩
end
end Nandakumar
#print axioms Nandakumar.each_edge_two
#print axioms Nandakumar.common_face_card
#print axioms Nandakumar.cell_locally_finite
