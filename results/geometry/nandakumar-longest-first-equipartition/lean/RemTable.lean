import QuadTable
namespace GreedyCut
open Set Finset
def remTable (x y : Pt) : Prop :=
  entry x y ((-2:ℝ),(3:ℝ)) ((20/51:ℝ),(35/17:ℝ)) (17188/2601:ℝ) ∨
  entry x y ((0:ℝ),(0:ℝ)) ((-2/3:ℝ),(13/3:ℝ)) (173/9:ℝ) ∨
  entry x y ((2/3:ℝ),(0:ℝ)) ((-20/17:ℝ),(65/17:ℝ)) (46861/2601:ℝ) ∨
  entry x y ((0:ℝ),(5:ℝ)) ((-2/3:ℝ),(1:ℝ)) (148/9:ℝ)
theorem rem_cap01 (s t : ℝ) : cap2 rem 0 1 s t = (0:ℝ)+(0:ℝ)*s+(2:ℝ)*t+(-2:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 rem 0 1 0 0 = (0:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (0:Fin 4)<k ∧ k<(1:Fin 4)) = ∅ := by decide
    rw [hF]
    norm_num [det,next,rem,A,B,C,D,E]
  have h1 : pCoef (rem 0) (rem 1) (eVec rem 0) = (0:ℝ) := by norm_num [pCoef,eVec,det,next,rem,A,B,C,D,E]
  have h2 : qCoef (rem 0) (rem 1) (eVec rem 1) = (2:ℝ) := by norm_num [qCoef,eVec,det,next,rem,A,B,C,D,E]
  have h3 : zCoef (eVec rem 0) (eVec rem 1) = (-2:ℝ) := by norm_num [zCoef,eVec,det,next,rem,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem rem_cap02 (s t : ℝ) : cap2 rem 0 2 s t = (2:ℝ)+(-2:ℝ)*s+(34/3:ℝ)*t+(-8:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 rem 0 2 0 0 = (2:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (0:Fin 4)<k ∧ k<(2:Fin 4)) = {1} := by decide
    rw [hF]
    norm_num [det,next,rem,A,B,C,D,E]
  have h1 : pCoef (rem 0) (rem 2) (eVec rem 0) = (-2:ℝ) := by norm_num [pCoef,eVec,det,next,rem,A,B,C,D,E]
  have h2 : qCoef (rem 0) (rem 2) (eVec rem 2) = (34/3:ℝ) := by norm_num [qCoef,eVec,det,next,rem,A,B,C,D,E]
  have h3 : zCoef (eVec rem 0) (eVec rem 2) = (-8:ℝ) := by norm_num [zCoef,eVec,det,next,rem,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem rem_cap03 (s t : ℝ) : cap2 rem 0 3 s t = (40/3:ℝ)+(-10:ℝ)*s+(0:ℝ)*t+(10:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 rem 0 3 0 0 = (40/3:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (0:Fin 4)<k ∧ k<(3:Fin 4)) = {1,2} := by decide
    rw [hF]
    norm_num [det,next,rem,A,B,C,D,E]
  have h1 : pCoef (rem 0) (rem 3) (eVec rem 0) = (-10:ℝ) := by norm_num [pCoef,eVec,det,next,rem,A,B,C,D,E]
  have h2 : qCoef (rem 0) (rem 3) (eVec rem 3) = (0:ℝ) := by norm_num [qCoef,eVec,det,next,rem,A,B,C,D,E]
  have h3 : zCoef (eVec rem 0) (eVec rem 3) = (10:ℝ) := by norm_num [zCoef,eVec,det,next,rem,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem rem_cap12 (s t : ℝ) : cap2 rem 1 2 s t = (0:ℝ)+(0:ℝ)*s+(10/3:ℝ)*t+(-10/3:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 rem 1 2 0 0 = (0:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (1:Fin 4)<k ∧ k<(2:Fin 4)) = ∅ := by decide
    rw [hF]
    norm_num [det,next,rem,A,B,C,D,E]
  have h1 : pCoef (rem 1) (rem 2) (eVec rem 1) = (0:ℝ) := by norm_num [pCoef,eVec,det,next,rem,A,B,C,D,E]
  have h2 : qCoef (rem 1) (rem 2) (eVec rem 2) = (10/3:ℝ) := by norm_num [qCoef,eVec,det,next,rem,A,B,C,D,E]
  have h3 : zCoef (eVec rem 1) (eVec rem 2) = (-10/3:ℝ) := by norm_num [zCoef,eVec,det,next,rem,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem rem_cap13 (s t : ℝ) : cap2 rem 1 3 s t = (10/3:ℝ)+(-10/3:ℝ)*s+(10:ℝ)*t+(4/3:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 rem 1 3 0 0 = (10/3:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (1:Fin 4)<k ∧ k<(3:Fin 4)) = {2} := by decide
    rw [hF]
    norm_num [det,next,rem,A,B,C,D,E]
  have h1 : pCoef (rem 1) (rem 3) (eVec rem 1) = (-10/3:ℝ) := by norm_num [pCoef,eVec,det,next,rem,A,B,C,D,E]
  have h2 : qCoef (rem 1) (rem 3) (eVec rem 3) = (10:ℝ) := by norm_num [qCoef,eVec,det,next,rem,A,B,C,D,E]
  have h3 : zCoef (eVec rem 1) (eVec rem 3) = (4/3:ℝ) := by norm_num [zCoef,eVec,det,next,rem,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem rem_cap23 (s t : ℝ) : cap2 rem 2 3 s t = (0:ℝ)+(0:ℝ)*s+(34/3:ℝ)*t+(-34/3:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 rem 2 3 0 0 = (0:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (2:Fin 4)<k ∧ k<(3:Fin 4)) = ∅ := by decide
    rw [hF]
    norm_num [det,next,rem,A,B,C,D,E]
  have h1 : pCoef (rem 2) (rem 3) (eVec rem 2) = (0:ℝ) := by norm_num [pCoef,eVec,det,next,rem,A,B,C,D,E]
  have h2 : qCoef (rem 2) (rem 3) (eVec rem 3) = (34/3:ℝ) := by norm_num [qCoef,eVec,det,next,rem,A,B,C,D,E]
  have h3 : zCoef (eVec rem 2) (eVec rem 3) = (-34/3:ℝ) := by norm_num [zCoef,eVec,det,next,rem,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem rem_pin_table {i j : Fin 4} {s t : ℝ}
    (h : admissible rem (20/3) i j s t) (hp : pinned s t) : remTable (edge rem i s) (edge rem j t) := by
  rcases h with ⟨hij,hs,ht,ha⟩
  rw [rem_area2] at ha
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · change cap2 rem 0 1 s t=20/3 ∨ cap2 rem 0 1 s t=(40/3:ℝ)-20/3 at ha
    change remTable (edge rem 0 s) (edge rem 1 t)
    rw [rem_cap01] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(10/3:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
      · have he : t=(10/3:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : s=(-7/3:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
      · have he : s=(-7/3:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
  · change cap2 rem 0 2 s t=20/3 ∨ cap2 rem 0 2 s t=(40/3:ℝ)-20/3 at ha
    change remTable (edge rem 0 s) (edge rem 2 t)
    rw [rem_cap02] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(7/17:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(7/17:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : t=(2:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
      · have he : t=(2:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
    · rcases ha with ha|ha
      · have he : s=(-7/3:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
      · have he : s=(-7/3:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
    · rcases ha with ha|ha
      · have he : s=(2/3:ℝ) := by linarith [ha]
        subst s
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : s=(2/3:ℝ) := by linarith [ha]
        subst s
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
  · change cap2 rem 0 3 s t=20/3 ∨ cap2 rem 0 3 s t=(40/3:ℝ)-20/3 at ha
    change remTable (edge rem 0 s) (edge rem 3 t)
    rw [rem_cap03] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : t=(1/3:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(1/3:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : s=(2/3:ℝ) := by linarith [ha]
        subst s
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : s=(2/3:ℝ) := by linarith [ha]
        subst s
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
  · change cap2 rem 1 2 s t=20/3 ∨ cap2 rem 1 2 s t=(40/3:ℝ)-20/3 at ha
    change remTable (edge rem 1 s) (edge rem 2 t)
    rw [rem_cap12] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(2:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
      · have he : t=(2:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : s=(-1:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
      · have he : s=(-1:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
  · change cap2 rem 1 3 s t=20/3 ∨ cap2 rem 1 3 s t=(40/3:ℝ)-20/3 at ha
    change remTable (edge rem 1 s) (edge rem 3 t)
    rw [rem_cap13] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(1/3:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(1/3:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : t=(10/17:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(10/17:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : s=(-1:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
      · have he : s=(-1:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
    · rcases ha with ha|ha
      · have he : s=(10/3:ℝ) := by linarith [ha]
        have Hb := hs.2
        exfalso; linarith
      · have he : s=(10/3:ℝ) := by linarith [ha]
        have Hb := hs.2
        exfalso; linarith
  · change cap2 rem 2 3 s t=20/3 ∨ cap2 rem 2 3 s t=(40/3:ℝ)-20/3 at ha
    change remTable (edge rem 2 s) (edge rem 3 t)
    rw [rem_cap23] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(10/17:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(10/17:ℝ) := by linarith [ha]
        subst t
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : s=(7/17:ℝ) := by linarith [ha]
        subst s
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : s=(7/17:ℝ) := by linarith [ha]
        subst s
        norm_num [remTable,entry,edge,mix,next,rem,A,B,C,D,E,lenSq,Prod.mk.injEq]
end GreedyCut
