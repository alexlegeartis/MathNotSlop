import Dilation

noncomputable section
namespace Squares
open Set Config

theorem square_injective : Function.Injective square := by
  intro p q e
  have hp : p ∈ square p := by
    exact ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩
  have hq : q ∈ square q := by
    exact ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩
  have hpq : p ∈ square q := by rw [←e]; exact hp
  have hqp : q ∈ square p := by rw [e]; exact hq
  simp only [square,rect,mem_prod,mem_Icc] at hpq hqp
  exact Prod.ext (le_antisymm hqp.1.1 hpq.1.1) (le_antisymm hqp.2.1 hpq.2.1)

theorem point_injective (C : Config) (hg : C.good) : Function.Injective C.point := by
  obtain ⟨ha,hb,_,_,_,_⟩ := hg
  intro i j h
  have hh := congrArg Prod.fst h
  fin_cases i <;> fin_cases j <;> try rfl
  · change (0:ℝ)=C.a at hh; exfalso; linarith
  · change (0:ℝ)=C.a+C.b at hh; exfalso; linarith
  · change C.a=0 at hh; exfalso; linarith
  · change C.a=C.a+C.b at hh; exfalso; linarith
  · change C.a+C.b=0 at hh; exfalso; linarith
  · change C.a+C.b=C.a at hh; exfalso; linarith

theorem family_injective (C : Config) (hg : C.good) : Function.Injective (square ∘ C.point) :=
  square_injective.comp (point_injective C hg)

theorem capoyleas_pach_distinct :
    ∃ A B : Fin 3 → Point,
      Function.Injective (square ∘ A) ∧ Function.Injective (square ∘ B) ∧
      (∀ i j, i ≠ j → pair (A i) (A j) < pair (B i) (B j)) ∧ unionArea B < unionArea A := by
  rcases witness with ⟨h1,h2,h3,h4,_⟩
  refine ⟨A.point,B.point,family_injective A goodA,family_injective B goodB,
    A.area_order B h1 h2 h3,?_⟩
  rw [point_area,point_area]
  exact h4

theorem local_nonidentification_distinct (ε : ℝ) (he : 0<ε) :
    ∃ A B : Fin 3 → Point,
      Function.Injective (square ∘ A) ∧ Function.Injective (square ∘ B) ∧
      (∀ i, |(A i).1|<ε ∧ |(A i).2|<ε) ∧
      (∀ i, |(B i).1|<ε ∧ |(B i).2|<ε) ∧
      (∀ i j, pair (A i) (A j) = pair (B i) (B j)) ∧ unionArea A < unionArea B := by
  obtain ⟨A,B,hA,hB,nA,nB,h1,h2,h3,h4⟩ := local_config_nonidentification ε he
  refine ⟨A.point,B.point,family_injective A hA,family_injective B hB,
    points_near A he hA nA,points_near B he hB nB,equal_pairs A B h1 h2 h3,?_⟩
  rw [point_area,point_area]
  exact h4

theorem local_strict_reversal_distinct (ε : ℝ) (he : 0<ε) :
    ∃ A B : Fin 3 → Point,
      Function.Injective (square ∘ A) ∧ Function.Injective (square ∘ B) ∧
      (∀ i, |(A i).1|<ε ∧ |(A i).2|<ε) ∧
      (∀ i, |(B i).1|<ε ∧ |(B i).2|<ε) ∧
      (∀ i j, i ≠ j → pair (A i) (A j) < pair (B i) (B j)) ∧ unionArea B < unionArea A := by
  obtain ⟨A,B,hA,hB,nA,nB,h1,h2,h3,h4⟩ := local_config_reversal ε he
  refine ⟨A.point,B.point,family_injective A hA,family_injective B hB,
    points_near A he hA nA,points_near B he hB nB,A.area_order B h1 h2 h3,?_⟩
  rw [point_area,point_area]
  exact h4

end Squares
