import PhysicalLocal

namespace SquareTwist

def Perimeter (p : P) : Prop := Paper p ∧ (p.1=0 ∨ p.1=20 ∨ p.2=0 ∨ p.2=20)

lemma horizontal_segment {a b y x : ℝ} (hab : a<b) (hl : a≤x) (hr : x≤b) : seg (a,y) (b,y) (x,y) := by
  have hd : 0<b-a := sub_pos.mpr hab
  refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hl) hd.le,(div_le_one hd).mpr (by linarith),Prod.ext ?_ ?_⟩
  · simp [mix]; field_simp [hd.ne']; ring
  · simp [mix]; ring
lemma vertical_segment {a b x y : ℝ} (hab : a<b) (hl : a≤y) (hr : y≤b) : seg (x,a) (x,b) (x,y) := by
  have hd : 0<b-a := sub_pos.mpr hab
  refine ⟨(y-a)/(b-a),div_nonneg (sub_nonneg.mpr hl) hd.le,(div_le_one hd).mpr (by linarith),Prod.ext ?_ ?_⟩
  · simp [mix]; ring
  · simp [mix]; field_simp [hd.ne']; ring

lemma boundary_segment_in_perimeter (i : Fin 20) {p : P} (h : edgeSeg (boundary i) p) : Perimeter p := by
  have hc : ∃ f : Face, ∃ j : Fin 4,boundary i=faceSide f j :=
    (face_edges_exact _).mp (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))))
  obtain ⟨f,j,he⟩ := hc
  have hp := closed_face_in_paper (edge_in_closed (face_strict f) (face_side_contains.mp (he ▸ h)))
  refine ⟨hp,?_⟩
  obtain ⟨t,ht,ht1,rfl⟩ := h
  have hz : ((boundary i).a.1=0 ∧ (boundary i).b.1=0) ∨
    ((boundary i).a.1=20 ∧ (boundary i).b.1=20) ∨
    ((boundary i).a.2=0 ∧ (boundary i).b.2=0) ∨
    ((boundary i).a.2=20 ∧ (boundary i).b.2=20) := by fin_cases i <;> decide
  rcases hz with h|h|h|h
  · left; simp [mix,rp,h.1,h.2]
  · right; left; simp [mix,rp,h.1,h.2]; ring
  · right; right; left; simp [mix,rp,h.1,h.2]
  · right; right; right; simp [mix,rp,h.1,h.2]; ring

/-- The list of twenty boundary segments is exactly the perimeter of the
original sheet; no interior patch boundary has been inserted. -/
theorem exact_perimeter (p : P) : Perimeter p ↔ ∃ i : Fin 20, edgeSeg (boundary i) p := by
  constructor
  · rintro ⟨⟨hx0,hx1,hy0,hy1⟩,h⟩
    rcases h with h|h|h|h
    · have hp : p=(0,p.2) := Prod.ext h rfl
      rw [hp]
      by_cases h0 : p.2≤5
      · refine ⟨0,?_⟩
        change seg (rp (0,0)) (rp (0,5)) (0,p.2)
        have ha : rp (0,0)=(0,0) := by norm_num [rp]
        have hb : rp (0,5)=(0,5) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      by_cases h1 : p.2≤9
      · refine ⟨2,?_⟩
        change seg (rp (0,5)) (rp (0,9)) (0,p.2)
        have ha : rp (0,5)=(0,5) := by norm_num [rp]
        have hb : rp (0,9)=(0,9) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      by_cases h2 : p.2≤11
      · refine ⟨3,?_⟩
        change seg (rp (0,9)) (rp (0,11)) (0,p.2)
        have ha : rp (0,9)=(0,9) := by norm_num [rp]
        have hb : rp (0,11)=(0,11) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      by_cases h3 : p.2≤15
      · refine ⟨4,?_⟩
        change seg (rp (0,11)) (rp (0,15)) (0,p.2)
        have ha : rp (0,11)=(0,11) := by norm_num [rp]
        have hb : rp (0,15)=(0,15) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      refine ⟨5,?_⟩
      change seg (rp (0,15)) (rp (0,20)) (0,p.2)
      have ha : rp (0,15)=(0,15) := by norm_num [rp]
      have hb : rp (0,20)=(0,20) := by norm_num [rp]
      rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
    · have hp : p=(20,p.2) := Prod.ext h rfl
      rw [hp]
      by_cases h0 : p.2≤5
      · refine ⟨15,?_⟩
        change seg (rp (20,0)) (rp (20,5)) (20,p.2)
        have ha : rp (20,0)=(20,0) := by norm_num [rp]
        have hb : rp (20,5)=(20,5) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      by_cases h1 : p.2≤9
      · refine ⟨16,?_⟩
        change seg (rp (20,5)) (rp (20,9)) (20,p.2)
        have ha : rp (20,5)=(20,5) := by norm_num [rp]
        have hb : rp (20,9)=(20,9) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      by_cases h2 : p.2≤11
      · refine ⟨17,?_⟩
        change seg (rp (20,9)) (rp (20,11)) (20,p.2)
        have ha : rp (20,9)=(20,9) := by norm_num [rp]
        have hb : rp (20,11)=(20,11) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      by_cases h3 : p.2≤15
      · refine ⟨18,?_⟩
        change seg (rp (20,11)) (rp (20,15)) (20,p.2)
        have ha : rp (20,11)=(20,11) := by norm_num [rp]
        have hb : rp (20,15)=(20,15) := by norm_num [rp]
        rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
      refine ⟨19,?_⟩
      change seg (rp (20,15)) (rp (20,20)) (20,p.2)
      have ha : rp (20,15)=(20,15) := by norm_num [rp]
      have hb : rp (20,20)=(20,20) := by norm_num [rp]
      rw [ha,hb]; exact vertical_segment (by norm_num) (by linarith) (by linarith)
    · have hp : p=(p.1,0) := Prod.ext rfl h
      rw [hp]
      by_cases h0 : p.1≤1
      · refine ⟨1,?_⟩
        change seg (rp (0,0)) (rp (1,0)) (p.1,0)
        have ha : rp (0,0)=(0,0) := by norm_num [rp]
        have hb : rp (1,0)=(1,0) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      by_cases h1 : p.1≤5
      · refine ⟨7,?_⟩
        change seg (rp (1,0)) (rp (5,0)) (p.1,0)
        have ha : rp (1,0)=(1,0) := by norm_num [rp]
        have hb : rp (5,0)=(5,0) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      by_cases h2 : p.1≤15
      · refine ⟨9,?_⟩
        change seg (rp (5,0)) (rp (15,0)) (p.1,0)
        have ha : rp (5,0)=(5,0) := by norm_num [rp]
        have hb : rp (15,0)=(15,0) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      by_cases h3 : p.1≤19
      · refine ⟨11,?_⟩
        change seg (rp (15,0)) (rp (19,0)) (p.1,0)
        have ha : rp (15,0)=(15,0) := by norm_num [rp]
        have hb : rp (19,0)=(19,0) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      refine ⟨13,?_⟩
      change seg (rp (19,0)) (rp (20,0)) (p.1,0)
      have ha : rp (19,0)=(19,0) := by norm_num [rp]
      have hb : rp (20,0)=(20,0) := by norm_num [rp]
      rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
    · have hp : p=(p.1,20) := Prod.ext rfl h
      rw [hp]
      by_cases h0 : p.1≤1
      · refine ⟨6,?_⟩
        change seg (rp (0,20)) (rp (1,20)) (p.1,20)
        have ha : rp (0,20)=(0,20) := by norm_num [rp]
        have hb : rp (1,20)=(1,20) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      by_cases h1 : p.1≤5
      · refine ⟨8,?_⟩
        change seg (rp (1,20)) (rp (5,20)) (p.1,20)
        have ha : rp (1,20)=(1,20) := by norm_num [rp]
        have hb : rp (5,20)=(5,20) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      by_cases h2 : p.1≤15
      · refine ⟨10,?_⟩
        change seg (rp (5,20)) (rp (15,20)) (p.1,20)
        have ha : rp (5,20)=(5,20) := by norm_num [rp]
        have hb : rp (15,20)=(15,20) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      by_cases h3 : p.1≤19
      · refine ⟨12,?_⟩
        change seg (rp (15,20)) (rp (19,20)) (p.1,20)
        have ha : rp (15,20)=(15,20) := by norm_num [rp]
        have hb : rp (19,20)=(19,20) := by norm_num [rp]
        rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
      refine ⟨14,?_⟩
      change seg (rp (19,20)) (rp (20,20)) (p.1,20)
      have ha : rp (19,20)=(19,20) := by norm_num [rp]
      have hb : rp (20,20)=(20,20) := by norm_num [rp]
      rw [ha,hb]; exact horizontal_segment (by norm_num) (by linarith) (by linarith)
  · rintro ⟨i,hi⟩; exact boundary_segment_in_perimeter i hi

end SquareTwist
