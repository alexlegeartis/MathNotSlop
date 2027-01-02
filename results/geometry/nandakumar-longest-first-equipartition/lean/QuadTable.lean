import Witness
namespace GreedyCut
open Set Finset
def entry (x y a b : Pt) (l : ℝ) : Prop := ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∧ lenSq x y=l
def quadTable (x y : Pt) : Prop :=
  entry x y ((-2:ℝ),(3:ℝ)) ((40/21:ℝ),(5/21:ℝ)) (10088/441:ℝ) ∨
  entry x y ((-2:ℝ),(3:ℝ)) ((20/21:ℝ),(55/21:ℝ)) (3908/441:ℝ) ∨
  entry x y ((0:ℝ),(0:ℝ)) ((2/3:ℝ),(10/3:ℝ)) (104/9:ℝ) ∨
  entry x y ((0:ℝ),(0:ℝ)) ((-2/3:ℝ),(13/3:ℝ)) (173/9:ℝ) ∨
  entry x y ((2:ℝ),(0:ℝ)) ((-20/21:ℝ),(85/21:ℝ)) (11069/441:ℝ) ∨
  entry x y ((2:ℝ),(0:ℝ)) ((-40/21:ℝ),(65/21:ℝ)) (10949/441:ℝ) ∨
  entry x y ((0:ℝ),(5:ℝ)) ((-2/3:ℝ),(1:ℝ)) (148/9:ℝ) ∨
  entry x y ((0:ℝ),(5:ℝ)) ((2/3:ℝ),(0:ℝ)) (229/9:ℝ)
theorem quad_cap01 (s t : ℝ) : cap2 quad 0 1 s t = (0:ℝ)+(0:ℝ)*s+(6:ℝ)*t+(-6:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 quad 0 1 0 0 = (0:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (0:Fin 4)<k ∧ k<(1:Fin 4)) = ∅ := by decide
    rw [hF]
    norm_num [det,next,quad,A,B,C,D,E]
  have h1 : pCoef (quad 0) (quad 1) (eVec quad 0) = (0:ℝ) := by norm_num [pCoef,eVec,det,next,quad,A,B,C,D,E]
  have h2 : qCoef (quad 0) (quad 1) (eVec quad 1) = (6:ℝ) := by norm_num [qCoef,eVec,det,next,quad,A,B,C,D,E]
  have h3 : zCoef (eVec quad 0) (eVec quad 1) = (-6:ℝ) := by norm_num [zCoef,eVec,det,next,quad,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem quad_cap02 (s t : ℝ) : cap2 quad 0 2 s t = (6:ℝ)+(-6:ℝ)*s+(14:ℝ)*t+(-4:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 quad 0 2 0 0 = (6:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (0:Fin 4)<k ∧ k<(2:Fin 4)) = {1} := by decide
    rw [hF]
    norm_num [det,next,quad,A,B,C,D,E]
  have h1 : pCoef (quad 0) (quad 2) (eVec quad 0) = (-6:ℝ) := by norm_num [pCoef,eVec,det,next,quad,A,B,C,D,E]
  have h2 : qCoef (quad 0) (quad 2) (eVec quad 2) = (14:ℝ) := by norm_num [qCoef,eVec,det,next,quad,A,B,C,D,E]
  have h3 : zCoef (eVec quad 0) (eVec quad 2) = (-4:ℝ) := by norm_num [zCoef,eVec,det,next,quad,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem quad_cap03 (s t : ℝ) : cap2 quad 0 3 s t = (20:ℝ)+(-10:ℝ)*s+(0:ℝ)*t+(10:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 quad 0 3 0 0 = (20:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (0:Fin 4)<k ∧ k<(3:Fin 4)) = {1,2} := by decide
    rw [hF]
    norm_num [det,next,quad,A,B,C,D,E]
  have h1 : pCoef (quad 0) (quad 3) (eVec quad 0) = (-10:ℝ) := by norm_num [pCoef,eVec,det,next,quad,A,B,C,D,E]
  have h2 : qCoef (quad 0) (quad 3) (eVec quad 3) = (0:ℝ) := by norm_num [qCoef,eVec,det,next,quad,A,B,C,D,E]
  have h3 : zCoef (eVec quad 0) (eVec quad 3) = (10:ℝ) := by norm_num [zCoef,eVec,det,next,quad,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem quad_cap12 (s t : ℝ) : cap2 quad 1 2 s t = (0:ℝ)+(0:ℝ)*s+(10:ℝ)*t+(-10:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 quad 1 2 0 0 = (0:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (1:Fin 4)<k ∧ k<(2:Fin 4)) = ∅ := by decide
    rw [hF]
    norm_num [det,next,quad,A,B,C,D,E]
  have h1 : pCoef (quad 1) (quad 2) (eVec quad 1) = (0:ℝ) := by norm_num [pCoef,eVec,det,next,quad,A,B,C,D,E]
  have h2 : qCoef (quad 1) (quad 2) (eVec quad 2) = (10:ℝ) := by norm_num [qCoef,eVec,det,next,quad,A,B,C,D,E]
  have h3 : zCoef (eVec quad 1) (eVec quad 2) = (-10:ℝ) := by norm_num [zCoef,eVec,det,next,quad,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem quad_cap13 (s t : ℝ) : cap2 quad 1 3 s t = (10:ℝ)+(-10:ℝ)*s+(10:ℝ)*t+(4:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 quad 1 3 0 0 = (10:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (1:Fin 4)<k ∧ k<(3:Fin 4)) = {2} := by decide
    rw [hF]
    norm_num [det,next,quad,A,B,C,D,E]
  have h1 : pCoef (quad 1) (quad 3) (eVec quad 1) = (-10:ℝ) := by norm_num [pCoef,eVec,det,next,quad,A,B,C,D,E]
  have h2 : qCoef (quad 1) (quad 3) (eVec quad 3) = (10:ℝ) := by norm_num [qCoef,eVec,det,next,quad,A,B,C,D,E]
  have h3 : zCoef (eVec quad 1) (eVec quad 3) = (4:ℝ) := by norm_num [zCoef,eVec,det,next,quad,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem quad_cap23 (s t : ℝ) : cap2 quad 2 3 s t = (0:ℝ)+(0:ℝ)*s+(14:ℝ)*t+(-14:ℝ)*s*t := by
  rw [cap_bilin]
  have h0 : cap2 quad 2 3 0 0 = (0:ℝ) := by
    unfold cap2; rw [edge_zero,edge_zero]
    have hF : Finset.univ.filter (fun k : Fin 4 => (2:Fin 4)<k ∧ k<(3:Fin 4)) = ∅ := by decide
    rw [hF]
    norm_num [det,next,quad,A,B,C,D,E]
  have h1 : pCoef (quad 2) (quad 3) (eVec quad 2) = (0:ℝ) := by norm_num [pCoef,eVec,det,next,quad,A,B,C,D,E]
  have h2 : qCoef (quad 2) (quad 3) (eVec quad 3) = (14:ℝ) := by norm_num [qCoef,eVec,det,next,quad,A,B,C,D,E]
  have h3 : zCoef (eVec quad 2) (eVec quad 3) = (-14:ℝ) := by norm_num [zCoef,eVec,det,next,quad,A,B,C,D,E]
  rw [h0,h1,h2,h3]
theorem quad_pin_table {i j : Fin 4} {s t : ℝ}
    (h : admissible quad (20/3) i j s t) (hp : pinned s t) : quadTable (edge quad i s) (edge quad j t) := by
  rcases h with ⟨hij,hs,ht,ha⟩
  rw [quad_area2] at ha
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · change cap2 quad 0 1 s t=20/3 ∨ cap2 quad 0 1 s t=20-20/3 at ha
    change quadTable (edge quad 0 s) (edge quad 1 t)
    rw [quad_cap01] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(10/9:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
      · have he : t=(20/9:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : s=(-1/9:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
      · have he : s=(-11/9:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
  · change cap2 quad 0 2 s t=20/3 ∨ cap2 quad 0 2 s t=20-20/3 at ha
    change quadTable (edge quad 0 s) (edge quad 2 t)
    rw [quad_cap02] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(1/21:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(11/21:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : t=(2/3:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(4/3:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
    · rcases ha with ha|ha
      · have he : s=(-1/9:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
      · have he : s=(-11/9:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
    · rcases ha with ha|ha
      · have he : s=(4/3:ℝ) := by linarith [ha]
        have Hb := hs.2
        exfalso; linarith
      · have he : s=(2/3:ℝ) := by linarith [ha]
        subst s
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
  · change cap2 quad 0 3 s t=20/3 ∨ cap2 quad 0 3 s t=20-20/3 at ha
    change quadTable (edge quad 0 s) (edge quad 3 t)
    rw [quad_cap03] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : t=(-1/3:ℝ) := by linarith [ha]
        have Hb := ht.1
        exfalso; linarith
      · have he : t=(1/3:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : s=(4/3:ℝ) := by linarith [ha]
        have Hb := hs.2
        exfalso; linarith
      · have he : s=(2/3:ℝ) := by linarith [ha]
        subst s
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
  · change cap2 quad 1 2 s t=20/3 ∨ cap2 quad 1 2 s t=20-20/3 at ha
    change quadTable (edge quad 1 s) (edge quad 2 t)
    rw [quad_cap12] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(2/3:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(4/3:ℝ) := by linarith [ha]
        have Hb := ht.2
        exfalso; linarith
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : s=(1/3:ℝ) := by linarith [ha]
        subst s
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : s=(-1/3:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
  · change cap2 quad 1 3 s t=20/3 ∨ cap2 quad 1 3 s t=20-20/3 at ha
    change quadTable (edge quad 1 s) (edge quad 3 t)
    rw [quad_cap13] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(-1/3:ℝ) := by linarith [ha]
        have Hb := ht.1
        exfalso; linarith
      · have he : t=(1/3:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : t=(10/21:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(20/21:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · have he : s=(1/3:ℝ) := by linarith [ha]
        subst s
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : s=(-1/3:ℝ) := by linarith [ha]
        have Hb := hs.1
        exfalso; linarith
    · rcases ha with ha|ha
      · have he : s=(20/9:ℝ) := by linarith [ha]
        have Hb := hs.2
        exfalso; linarith
      · have he : s=(10/9:ℝ) := by linarith [ha]
        have Hb := hs.2
        exfalso; linarith
  · change cap2 quad 2 3 s t=20/3 ∨ cap2 quad 2 3 s t=20-20/3 at ha
    change quadTable (edge quad 2 s) (edge quad 3 t)
    rw [quad_cap23] at ha
    rcases hp with rfl|rfl|rfl|rfl
    · rcases ha with ha|ha
      · have he : t=(10/21:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : t=(20/21:ℝ) := by linarith [ha]
        subst t
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · exfalso; linarith [ha]
      · exfalso; linarith [ha]
    · rcases ha with ha|ha
      · have he : s=(11/21:ℝ) := by linarith [ha]
        subst s
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
      · have he : s=(1/21:ℝ) := by linarith [ha]
        subst s
        norm_num [quadTable,entry,edge,mix,next,quad,A,B,C,D,E,lenSq,Prod.mk.injEq]
end GreedyCut
