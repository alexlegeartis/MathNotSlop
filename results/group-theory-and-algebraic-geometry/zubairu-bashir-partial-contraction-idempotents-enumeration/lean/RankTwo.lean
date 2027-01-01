import Small
namespace ZB
open Finset PowerSeries
noncomputable section

def endShape (D : ℕ) : Shape D :=
  ⟨{0,Fin.last D},by simp,by simp⟩

lemma shape_two {D : ℕ} (T : Shape D) (hD : 0<D) :
    T.val.card=2 ↔ T=endShape D := by
  have he : (0:Fin (D+1))≠Fin.last D := by
    intro h
    have H := congrArg Fin.val h
    simp at H
    omega
  have hcard : (endShape D).val.card=2 := by
    simp [endShape,he]
  refine ⟨fun h=>Subtype.ext ?_,fun h=>h ▸ hcard⟩
  symm
  apply Finset.eq_of_subset_of_card_le ?_ (by rw [h,hcard])
  intro x hx
  simp only [endShape,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact T.property.1
  · exact T.property.2

lemma shape_two_span {D : ℕ} (T : Shape D) (h : T.val.card=2) : 0<D := by
  by_contra! hD
  have e : D=0 := by omega
  subst D
  have hc := card_le_univ T.val
  rw [h,Fintype.card_fin] at hc
  omega

lemma shape_one_span {D : ℕ} (T : Shape D) (h : T.val.card=1) : D=0 := by
  by_contra hD
  have hpos : 0<D := Nat.pos_of_ne_zero hD
  have he : (0:Fin (D+1))≠Fin.last D := by
    intro h
    have H := congrArg Fin.val h
    simp at H
    omega
  have H : ({0,Fin.last D} : Finset (Fin (D+1))) ⊆ T.val := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact T.property.1
    · exact T.property.2
  have hc := card_le_card H
  simp [he,h] at hc

def endState (D : ℕ) : Fin 2 → State (endShape D).val :=
  fun i => if i=0 then ⟨0,(endShape D).property.1⟩ else ⟨Fin.last D,(endShape D).property.2⟩

def endEquiv (D : ℕ) (hD : 0<D) : Fin 2 ≃ State (endShape D).val :=
  Equiv.ofBijective (endState D) (by
    constructor
    · intro a b he
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        have h := congrArg (fun x : State (endShape D).val => x.val.val) he
        simp [endState] at h
        omega
    · intro x
      have hx := x.property
      simp only [endShape,mem_insert,mem_singleton] at hx
      rcases hx with hx|hx
      · exact ⟨0,Subtype.ext (by simpa [endState] using hx.symm)⟩
      · exact ⟨1,Subtype.ext (by simpa [endState] using hx.symm)⟩)

def endLabels (D : ℕ) : Fin 2 → ℕ := fun i=>if i=0 then 0 else D
lemma end_labels (D : ℕ) (hD : 0<D) (i : Fin 2) :
    label (endShape D).val (endEquiv D hD i)=endLabels D i := by
  change label (endShape D).val (endState D i)=_
  fin_cases i <;> simp [endState,endLabels,label]
lemma end_lo (D : ℕ) (hD : 0<D) :
    endEquiv D hD 0 = lo (endShape D).val (shape_nonempty (endShape D)) := by
  apply Subtype.ext
  change (endState D 0).val = (endShape D).val.min' (shape_nonempty (endShape D))
  rw [shape_min]
  simp [endState]
lemma end_hi (D : ℕ) (hD : 0<D) :
    endEquiv D hD 1 = hi (endShape D).val (shape_nonempty (endShape D)) := by
  apply Subtype.ext
  change (endState D 1).val = (endShape D).val.max' (shape_nonempty (endShape D))
  rw [shape_max]
  simp [endState]

variable {R : Type*} [CommRing R]
lemma end_series (D : ℕ) (hD : 0<D) (v:R) (i : Fin 2) :
    tailSeries (label (endShape D).val) (endEquiv D hD i) v =
    tailSeries (endLabels D) i v := by
  apply PowerSeries.ext
  intro n
  simp only [tailSeries,coeff_mk]
  symm
  apply tail_relabel (endLabels D) (label (endShape D).val) (endEquiv D hD)
  intro a b
  rw [end_labels,end_labels]

lemma end_series_same (D : ℕ) (hD : 0<D) (v:R) :
    tailSeries (endLabels D) (1:Fin 2) v=tailSeries (endLabels D) 0 v := by
  apply PowerSeries.ext
  intro n
  simp only [tailSeries,coeff_mk]
  have iso : ∀ a b, Nat.dist (endLabels D a) (endLabels D b) =
      Nat.dist (endLabels D (Equiv.swap (0:Fin 2) 1 a)) (endLabels D (Equiv.swap (0:Fin 2) 1 b)) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Nat.dist_comm]
  simpa using tail_relabel (endLabels D) (endLabels D) (Equiv.swap (0:Fin 2) 1) iso 1 n v

/-- The summand attached to any two-point shape is exactly the square of a
single reciprocal series, with the displayed denominator. -/
theorem rank_two_piece {D : ℕ} (T : Shape D) (hc:T.val.card=2) (u v:R) :
    ∃ H:PowerSeries R, H*(1-C (1+v)*X-C v*X^D)=1 ∧
      piece T u v=C ((u*v)^2)*(X^(D+1)*H^2) := by
  have hD := shape_two_span T hc
  have hT := (shape_two T hD).mp hc
  subst T
  refine ⟨tailSeries (endLabels D) 0 v, twoTail (endLabels D) v D hD (by simp [endLabels,Nat.dist]),?_⟩
  unfold piece
  rw [hc,← end_lo D hD,← end_hi D hD,end_series D hD v 0,end_series D hD v 1,end_series_same D hD v]
  simp only [pow_two]

end
end ZB
