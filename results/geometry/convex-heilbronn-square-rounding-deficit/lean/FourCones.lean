import Closure
import Mathlib.Tactic.FinCases

namespace OSP.HeilbronnRounding

def corner (i : Fin 4) : ℝ × ℝ :=
  if i.val=0 then (1,0) else if i.val=1 then (0,1) else if i.val=2 then (-1,0) else (0,-1)

theorem cross_step_corner (i : Fin 4) :
    cross (corner i) (corner (i+1))=1 := by
  fin_cases i <;> norm_num [corner,cross,Fin.add_def]

theorem corner_box (i : Fin 4) : unitBox (corner i) := by
  fin_cases i <;> norm_num [unitBox,corner]

theorem cross_move_unbounded (u v z : ℝ × ℝ) :
    |cross u z-cross v z| ≤ move u v*(|z.1|+|z.2|) := by
  have h : cross u z-cross v z = (u.1-v.1)*z.2-(u.2-v.2)*z.1 := by
    unfold cross
    ring
  rw [h]
  calc
    _ ≤ |(u.1-v.1)*z.2|+|(u.2-v.2)*z.1| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      unfold move
      nlinarith only [mul_nonneg (abs_nonneg (u.1-v.1)) (abs_nonneg z.1),
        mul_nonneg (abs_nonneg (u.2-v.2)) (abs_nonneg z.2)]

theorem signs_around_corners (z : ℝ × ℝ) :
    (∃ i : Fin 4, (|z.1|+|z.2|)/2 ≤ cross (corner i) z) ∧
    (∃ i : Fin 4, cross (corner i) z ≤ -(|z.1|+|z.2|)/2) := by
  have H (w : ℝ × ℝ) : ∃ i : Fin 4, (|w.1|+|w.2|)/2 ≤ cross (corner i) w := by
    rcases le_total |w.1| |w.2| with h|h
    · rcases le_or_gt 0 w.2 with hz|hz
      · exact ⟨0,by simp [corner,cross,abs_of_nonneg hz] at *; linarith only [h]⟩
      · exact ⟨2,by norm_num [corner,cross,abs_of_neg hz] at *; linarith only [h]⟩
    · rcases le_or_gt 0 w.1 with hz|hz
      · exact ⟨3,by norm_num [corner,cross,abs_of_nonneg hz] at *; linarith only [h]⟩
      · exact ⟨1,by norm_num [corner,cross,abs_of_neg hz] at *; linarith only [h]⟩
  refine ⟨H z,?_⟩
  obtain ⟨i,hi⟩ := H (-z.1,-z.2)
  refine ⟨i,?_⟩
  simp only [abs_neg] at hi
  have E : cross (corner i) (-z.1,-z.2) = -cross (corner i) z := by
    unfold cross
    simp
    ring
  rw [E] at hi
  linarith only [hi]

theorem next_positive_negative (s : Fin 4→ℝ)
    (hpos : ∃ i,0≤s i) (hneg : ∃ i,s i≤0) :
    ∃ i,0≤s i ∧ s (i+1)≤0 := by
  classical
  by_contra! H
  have H0 := H 0
  have H1 := H 1
  have H2 := H 2
  have H3 := H 3
  change 0≤s 0 → 0<s 1 at H0
  change 0≤s 1 → 0<s 2 at H1
  change 0≤s 2 → 0<s 3 at H2
  change 0≤s 3 → 0<s 0 at H3
  obtain ⟨i,hi⟩ := hpos
  obtain ⟨j,hj⟩ := hneg
  have HH : 0≤s 0 := by
    fin_cases i
    · exact hi
    · exact (H3 ((H2 ((H1 hi).le)).le)).le
    · exact (H3 ((H2 hi).le)).le
    · exact (H3 hi).le
  have h1 := H0 HH
  have h2 := H1 h1.le
  have h3 := H2 h2.le
  have h0 := H3 h3.le
  fin_cases j <;> exact (not_lt_of_ge hj) (by assumption)

theorem sampled_cones_cover (u : Fin 4→ℝ × ℝ) (Δ:ℝ)
    (hΔ : Δ≤1/4) (hu : ∀ i,unitBox (u i)) (hclose : ∀ i,move (u i) (corner i)≤Δ)
    (z : ℝ × ℝ) :
    ∃ (i : Fin 4) (a b : ℝ), 0≤a ∧ 0≤b ∧ a+b≤4*(|z.1|+|z.2|) ∧
      (a*(u i).1+b*(u (i+1)).1,a*(u i).2+b*(u (i+1)).2)=z := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := signs_around_corners z
  have U (i : Fin 4) : |cross (u i) z-cross (corner i) z| ≤ Δ*(|z.1|+|z.2|) :=
    (cross_move_unbounded _ _ _).trans (mul_le_mul_of_nonneg_right (hclose i) (by positivity))
  have bound := mul_le_mul_of_nonneg_right hΔ (show 0≤|z.1|+|z.2| by positivity)
  have hZ : 0≤|z.1|+|z.2| := by positivity
  have hpos : 0≤cross (u p) z := by linarith only [hp,hZ,bound,(abs_le.mp (U p)).1]
  have hneg : cross (u q) z≤0 := by linarith only [hq,hZ,bound,(abs_le.mp (U q)).2]
  obtain ⟨i,hi,hj⟩ := next_positive_negative (fun i=>cross (u i) z) ⟨p,hpos⟩ ⟨q,hneg⟩
  have anti : cross z (u (i+1)) = -cross (u (i+1)) z := by unfold cross; ring
  rw [← neg_nonneg,← anti] at hj
  let det := sampled_adjacent_det (hu (i+1)) (corner_box i) (cross_step_corner i)
    (hclose i) (hclose (i+1)) hΔ
  obtain ⟨a,b,ha,hb,hc,he⟩ := close_cone (u i) (u (i+1)) z (hu _) (hu _) det hi hj
  exact ⟨i,a,b,ha,hb,hc,he⟩

#print axioms sampled_cones_cover
end OSP.HeilbronnRounding
