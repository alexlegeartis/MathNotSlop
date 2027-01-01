import Base
namespace Larman
noncomputable section

def normalise (v : V) : V := (Real.sqrt (dot v v))⁻¹ • v
lemma unit_normalise {v : V} (hv : v ≠ 0) : dot (normalise v) (normalise v) = 1 := by
  have hp := dot_pos hv
  have hz : Real.sqrt (dot v v) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hs := Real.sq_sqrt hp.le
  unfold normalise
  rw [dot_smul_left,dot_smul_right]
  field_simp
  nlinarith
lemma inA_normal (u : V) : ∃ n : V, dot n n = 1 ∧ dot n u = 0 ∧ n.2.2.1 = 0 ∧ n.2.2.2 = 0 := by
  by_cases hu : u.1 = 0 ∧ u.2.1 = 0
  · exact ⟨e₁,by norm_num [dot,e₁],by simp [dot,e₁,hu.1],rfl,rfl⟩
  let v : V := (u.2.1,-u.1,0,0)
  have hv : v ≠ 0 := by
    intro he
    apply hu
    exact ⟨neg_eq_zero.mp (congrArg (fun x : V => x.2.1) he),congrArg Prod.fst he⟩
  refine ⟨normalise v,unit_normalise hv,?_,?_,?_⟩
  · rw [normalise,dot_smul_left]
    have h : dot v u = 0 := by dsimp [v,dot]; ring
    simp [h]
  · simp [normalise,v]
  · simp [normalise,v]
lemma inB_normal (u : V) : ∃ n : V, dot n n = 1 ∧ dot n u = 0 ∧ n.1 = 0 ∧ n.2.1 = 0 := by
  by_cases hu : u.2.2.1 = 0 ∧ u.2.2.2 = 0
  · exact ⟨e₃,by norm_num [dot,e₃],by simp [dot,e₃,hu.1],rfl,rfl⟩
  let v : V := (0,0,u.2.2.2,-u.2.2.1)
  have hv : v ≠ 0 := by
    intro he
    apply hu
    exact ⟨neg_eq_zero.mp (congrArg (fun x : V => x.2.2.2) he),congrArg (fun x : V => x.2.2.1) he⟩
  refine ⟨normalise v,unit_normalise hv,?_,?_,?_⟩
  · rw [normalise,dot_smul_left]
    have h : dot v u = 0 := by dsimp [v,dot]; ring
    simp [h]
  · simp [normalise,v]
  · simp [normalise,v]

lemma refl_norm {n : V} (hn : dot n n = 1) (x : V) :
    dot (refl n 0 x) (refl n 0 x) = dot x x := by
  simp only [refl,sub_zero,dot_sub_left,dot_sub_right,dot_smul_left,dot_smul_right,hn,dot_comm n x]
  ring

lemma reflA {n : V} (hn : dot n n = 1) (h1 : n.2.2.1 = 0) (h2 : n.2.2.2 = 0) (x : V) :
    F (refl n 0 x) = F x := by
  have hb : b (refl n 0 x) = b x := by simp [b,refl,h1,h2]
  have h := refl_norm hn x
  rw [dot_self,dot_self,hb] at h
  have ha : a (refl n 0 x) = a x := by linarith
  simp [F,ha,hb]
lemma reflB {n : V} (hn : dot n n = 1) (h1 : n.1 = 0) (h2 : n.2.1 = 0) (x : V) :
    F (refl n 0 x) = F x := by
  have ha : a (refl n 0 x) = a x := by simp [a,refl,h1,h2]
  have h := refl_norm hn x
  rw [dot_self,dot_self,ha] at h
  have hb : b (refl n 0 x) = b x := by linarith
  simp [F,ha,hb]

lemma two_mirrors (u : V) (c : ℝ) :
    ∃ n m : V, Mirror K u c n 0 ∧ Mirror K u c m 0 ∧ dot n m = 0 := by
  obtain ⟨n,hn,hnu,h1,h2⟩ := inA_normal u
  obtain ⟨m,hm,hmu,h3,h4⟩ := inB_normal u
  refine ⟨n,m,⟨hn,hnu,?_⟩,⟨hm,hmu,?_⟩,?_⟩
  · intro x _
    change (F x ≤ 1 ↔ F (refl n 0 x) ≤ 1)
    rw [reflA hn h1 h2]
  · intro x _
    change (F x ≤ 1 ↔ F (refl m 0 x) ≤ 1)
    rw [reflB hm h3 h4]
  · simp [dot,h1,h2,h3,h4]

theorem every_larman {x : V} (hx : x ∈ interior K) : LarmanPoint K x := by
  refine ⟨hx,fun u _ => ?_⟩
  obtain ⟨n,m,h,_,_⟩ := two_mirrors u (dot x u)
  exact ⟨n,0,h⟩
theorem q_revolution : RevolutionPoint K q := by
  refine ⟨q_int,fun u _ => ?_⟩
  obtain ⟨n,hn,hnu,h1,h2⟩ := inB_normal u
  have hq : dot q n = 0 := by simp [q,dot,h1,h2]
  refine ⟨n,?_⟩
  rw [hq]
  refine ⟨hn,hnu,?_⟩
  intro x _
  change (F x ≤ 1 ↔ F (refl n 0 x) ≤ 1)
  rw [reflB hn h1 h2]

end
end Larman
