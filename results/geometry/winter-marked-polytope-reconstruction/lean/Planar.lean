import Height
open scoped BigOperators
namespace Winter
noncomputable section

theorem sq2_pos {a : P2} (ha : a ≠ 0) : 0 < sq2 a := by
  rcases a with ⟨x,y⟩
  unfold sq2
  simp only [ne_eq, Prod.mk_eq_zero] at ha
  by_contra hn
  push Not at hn
  have hx : x=0 := by nlinarith [sq_nonneg y]
  have hy : y=0 := by nlinarith [sq_nonneg x]
  exact ha ⟨hx,hy⟩

def rot (u x : P2) : P2 :=
  (u.1*x.1-u.2*x.2, u.2*x.1+u.1*x.2)

theorem rot_sq (u x : P2) : sq2 (rot u x) = sq2 u * sq2 x := by
  unfold sq2 rot
  ring

theorem rot_dist (u x y : P2) :
    dist2 (rot u x) (rot u y) = sq2 u * dist2 x y := by
  unfold sq2 rot dist2
  ring

theorem rot_det (u x y : P2) :
    det2 (rot u x) (rot u y) = sq2 u * det2 x y := by
  unfold sq2 rot det2
  ring

theorem rotation_match (x y : P2) (hy : y ≠ 0) (hxy : sq2 x=sq2 y) :
    ∃ u : P2, sq2 u=1 ∧ rot u y=x := by
  let u := (dot2 y x/sq2 y, det2 y x/sq2 y)
  have hn := (sq2_pos hy).ne'
  refine ⟨u, ?_, ?_⟩
  · have hh : dot2 y x ^ 2 + det2 y x ^ 2 = sq2 y * sq2 x := by
      unfold dot2 det2 sq2
      ring
    change (dot2 y x/sq2 y)^2+(det2 y x/sq2 y)^2=1
    field_simp [hn]
    rw [hh,hxy]
    ring
  · apply Prod.ext
    · change dot2 y x / sq2 y * y.1 - det2 y x / sq2 y * y.2 = x.1
      field_simp [hn]
      unfold sq2 dot2 det2
      ring
    · change det2 y x / sq2 y * y.1 + dot2 y x / sq2 y * y.2 = x.2
      field_simp [hn]
      unfold sq2 dot2 det2
      ring

theorem point_determined {a b c : P2} (ha : a ≠ 0)
    (hs : sq2 b=sq2 c) (hl : dist2 a b=dist2 a c)
    (hd : det2 a b=det2 a c) : b=c := by
  have hdot : dot2 a b=dot2 a c := by
    unfold sq2 at hs
    unfold dist2 at hl
    unfold dot2
    linarith
  have h₁ (x : P2) : a.1*dot2 a x-a.2*det2 a x=sq2 a*x.1 := by
    unfold dot2 det2 sq2; ring
  have h₂ (x : P2) : a.2*dot2 a x+a.1*det2 a x=sq2 a*x.2 := by
    unfold dot2 det2 sq2; ring
  apply Prod.ext
  · apply mul_left_cancel₀ (sq2_pos ha).ne'
    rw [← h₁, ← h₁, hdot,hd]
  · apply mul_left_cancel₀ (sq2_pos ha).ne'
    rw [← h₂, ← h₂, hdot,hd]

/-- Rotate the cyclic labels so that the only possible zero vertex is last. -/
theorem order_nonzero {n : ℕ} (x : Fin (n+2) → P2) (hx : Function.Injective x) :
    ∃ η : Equiv.Perm (Fin (n+2)),
      (∀ i, η (finRotate _ i) = finRotate _ (η i)) ∧
      ∀ i, i ≠ Fin.last (n+1) → x (η i) ≠ 0 := by
  classical
  by_cases hz : ∃ k, x k=0
  · obtain ⟨k,hk⟩ := hz
    let η := finCycle (k-Fin.last (n+1))
    have hend : η (Fin.last (n+1))=k := by
      simp [η, sub_eq_add_neg, add_left_comm]
    refine ⟨η, ?_, ?_⟩
    · intro i
      simp [η, add_comm, add_left_comm, add_assoc]
    · intro i hi hxi
      exact hi (η.injective (hx (hxi.trans hk.symm) |>.trans hend.symm))
  · exact ⟨Equiv.refl _,fun _ => rfl,fun i _ hi => hz ⟨i,hi⟩⟩

theorem cyclic_code_determines {n : ℕ}
    (x y : Fin (n+2) → P2) (hx : Function.Injective x)
    (hs : ∀ i, sq2 (x i)=sq2 (y i))
    (hl : ∀ i, dist2 (x i) (x (finRotate _ i)) =
      dist2 (y i) (y (finRotate _ i)))
    (hd : ∀ i, det2 (x i) (x (finRotate _ i)) =
      det2 (y i) (y (finRotate _ i))) :
    ∀ i j, dist2 (x i) (x j)=dist2 (y i) (y j) := by
  obtain ⟨η,he,hη⟩ := order_nonzero x hx
  have h0 : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hx0 := hη 0 h0
  have hy0 : y (η 0) ≠ 0 := by
    intro h
    have := hs (η 0)
    rw [h] at this
    have hp := sq2_pos hx0
    simp [sq2] at this hp
    linarith
  obtain ⟨u,hu,hu0⟩ := rotation_match (x (η 0)) (y (η 0)) hy0 (hs (η 0))
  have hall (i : Fin (n+2)) : x (η i)=rot u (y (η i)) := by
    induction i using Fin.induction with
    | zero => exact hu0.symm
    | succ i ih =>
      have hi : i.castSucc ≠ Fin.last (n+1) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      have hnext : finRotate (n+2) i.castSucc = i.succ := by
        exact finRotate_of_lt i.isLt
      have hs' := hs (η i.succ)
      have hl' := hl (η i.castSucc)
      have hd' := hd (η i.castSucc)
      rw [← he,hnext] at hl' hd'
      apply point_determined (hη i.castSucc hi)
      · rw [rot_sq,hu,one_mul]; exact hs'
      · calc
          dist2 (x (η i.castSucc)) (x (η i.succ)) =
              dist2 (y (η i.castSucc)) (y (η i.succ)) := hl'
          _ = dist2 (rot u (y (η i.castSucc))) (rot u (y (η i.succ))) := by
            rw [rot_dist,hu,one_mul]
          _ = _ := by rw [← ih]
      · calc
          det2 (x (η i.castSucc)) (x (η i.succ)) =
              det2 (y (η i.castSucc)) (y (η i.succ)) := hd'
          _ = det2 (rot u (y (η i.castSucc))) (rot u (y (η i.succ))) := by
            rw [rot_det,hu,one_mul]
          _ = _ := by rw [← ih]
  intro i j
  obtain ⟨i',rfl⟩ := η.surjective i
  obtain ⟨j',rfl⟩ := η.surjective j
  rw [hall i',hall j',rot_dist,hu,one_mul]

end
end Winter
