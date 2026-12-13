import SingleSite
import Mathlib.Data.Fin.Tuple.Sort
open Set
open scoped BigOperators
namespace Alexander

/-- Cyclic unit-arc perimeter formula on a radius less than one.
Consecutive coincident points are allowed; their zero gaps contribute zero. -/
def OrderedCircleRule (per : Set Plane → ℝ) : Prop :=
  ∀ (n : ℕ) (R : ℝ) (θ : Fin (n+1) → ℝ), 0<R → R<1 → Monotone θ →
     θ (Fin.last n)-θ 0≤2*Real.pi →
     per (ballHull (range (polar R∘θ))) =
      (∑ i : Fin n, gap R (θ i.succ-θ i.castSucc)) +
      gap R (2*Real.pi-(θ (Fin.last n)-θ 0))

theorem five_arc_compare (per : Set Plane → ℝ) (circle : OrderedCircleRule per)
    {R : ℝ} (hR : 0<R) (hR₁ : R<1) (α : Fin 5 → ℝ) (hα : ∀ i, α i∈angleWindow (2/5)) :
    per (ballHull (range (polar R∘α)))≤8*Real.arcsin (p*R) := by
  let θ := α∘Tuple.sort α
  have hm : Monotone θ := Tuple.monotone_sort α
  have hr : range (polar R∘θ)=range (polar R∘α) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Tuple.sort α i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(Tuple.sort α).symm i,by simp [θ,Function.comp_def]⟩
  have hs : θ 4-θ 0≤Real.pi+2*Real.arcsin (2/5) := by
    have H := (hα (Tuple.sort α 4)).2
    have J := (hα (Tuple.sort α 0)).1
    change θ 4 ≤ _ at H
    change _ ≤ θ 0 at J
    linarith
  have hs' : θ 4-θ 0≤2*Real.pi := hs.trans (by linarith [Real.arcsin_le_pi_div_two (2/5)])
  have hstep (i : Fin 4) : 0≤θ i.succ-θ i.castSucc :=
    sub_nonneg.2 (hm (show i.castSucc ≤ i.succ by exact Nat.le_succ i.val))
  rw [← hr,circle 4 R θ hR hR₁ hm hs']
  rw [Fin.sum_univ_four]
  have F := finite_arc_envelope40 (R := R) ⟨hR.le,hR₁⟩
    (hstep 0) (hstep 1) (hstep 2) (hstep 3)
    (show (θ 1-θ 0)+(θ 2-θ 1)+(θ 3-θ 2)+(θ 4-θ 3)≤Real.pi+2*Real.arcsin (2/5) by linarith)
  change gap R (θ 1-θ 0) + gap R (θ 2-θ 1) + gap R (θ 3-θ 2) + gap R (θ 4-θ 3) +
      gap R (2*Real.pi-(θ 4-θ 0)) ≤ _
  rw [show θ 4-θ 0=(θ 1-θ 0)+(θ 2-θ 1)+(θ 3-θ 2)+(θ 4-θ 3) by ring]
  exact F

theorem five_cap_compare (per : Set Plane → ℝ) (dual : DualRule per) (pm : PerimeterMix per)
    (mono : BoundedPerimeterMono per) (circle : OrderedCircleRule per)
    {R : ℝ} (hR : 0<R) (hR₁ : R<1) (y : Fin 5 → Plane) (hy : ∀ i, y i∈cap R ((2/5)*R)) :
    per (ballHull (range y))≤8*Real.arcsin (p*R) := by
  obtain ⟨θ,hθ,hper⟩ := push_finite_to_arc per dual pm mono hR hR₁.le
    (show 0≤(2:ℝ)/5 by norm_num) (by norm_num) y hy
  exact hper.trans (five_arc_compare per circle hR hR₁ θ hθ)

theorem labelled_single_site {ι : Type} [Fintype ι] (per : Set Plane → ℝ)
    (kirsz : OnePointExtension) (four : FourDiskRule per) (dual : DualRule per)
    (regularRule : RegularPolygonRule per) (pm : PerimeterMix per) (circle : OrderedCircleRule per)
    (inv : ∀ q a b S, a^2+b^2=1 → per (normalize q a b '' S)=per S)
    (mono : BoundedPerimeterMono per) (x y : ι → Plane) (outer : Fin 4 → ι) (extra : ι)
    {R : ℝ} (hR : 0<R) (hR₁ : R≤1)
    (houter : ∀ i, x (outer i) = regular R 4 i)
    (hin : ∀ i∉range outer, x i ∈ disk (0,0) ((2/5)*R))
    (hcard : ∀ i∉range outer, i=extra) (hcon : Contract x y) :
    per (unitMeet (range x)) ≤ per (unitMeet (range y)) := by
  classical
  have hk : 0≤(2:ℝ)/5 ∧ (2:ℝ)/5<1 := by norm_num
  have hX : range x ⊆ disk (0,0) R := by
    rintro _ ⟨i,rfl⟩
    by_cases H : i∈range outer
    · obtain ⟨j,rfl⟩ := H
      rw [houter]; exact regular_disk _
    · exact (hin i H).trans (pow_le_pow_left₀ (mul_nonneg hk.1 hR.le)
        (by simpa using mul_le_mul_of_nonneg_right hk.2.le hR.le : (2/5)*R≤R) 2)
  obtain ⟨q,hq⟩ := kirsz ι x y (0,0) hcon
  have hY : range y ⊆ disk q R := by rintro _ ⟨i,rfl⟩; exact (hq i).trans (hX ⟨i,rfl⟩)
  have nx : (range x).Nonempty := ⟨x (outer 0),⟨outer 0,rfl⟩⟩
  have ny : (range y).Nonempty := ⟨y (outer 0),⟨outer 0,rfl⟩⟩
  have Dx := dual _ (Set.finite_range x) nx (unitMeet_of_subset_disk hR.le hR₁ hX)
  have Dy := dual _ (Set.finite_range y) ny (unitMeet_of_subset_disk hR.le hR₁ hY)
  suffices H : per (ballHull (range y)) ≤ per (ballHull (range x)) by linarith
  by_cases H : R=1
  · have hb : (0:ℝ)^2+(1:ℝ)^2=1 := by norm_num
    have hZ : normalize q 0 1 '' range y ⊆ disk (0,0) 1 := by
      rw [← normalize_apply_self q 0 1,← disk_normalize_image q hb q 1]
      exact image_mono (by simpa [H] using hY)
    have H₀ : (1,0)∈range x := ⟨outer 0,by rw [houter,H,square_unit_east]⟩
    have H₂ : (-1,0)∈range x := ⟨outer 2,by rw [houter,H,square_unit_west]⟩
    have F := radius_one_perimeter (by simpa [H] using hX) hZ H₀ H₂ per mono
    rw [← ballHull_normalize_image q hb (range y),inv q 0 1 (ballHull (range y)) hb] at F
    exact F
  have hRlt := lt_of_le_of_ne hR₁ H
  have hB : range (x∘outer) ⊆ range x := by rintro _ ⟨i,rfl⟩; exact ⟨outer i,rfl⟩
  have hBx : per (ballHull (range (x∘outer)))≤per (ballHull (range x)) :=
    mono _ _ _ _ (ballHull_of_subset hR.le hR₁ hX) (ballHull_mono hB)
  rcases outer_subset_or_inner_support y outer q with hB' | ⟨i,hi,a,b,hab,hs⟩
  · have H := hull_of_inside (show range (y∘outer)⊆range y by rintro _ ⟨i,rfl⟩; exact ⟨outer i,rfl⟩) hB'
    rw [H]
    exact (four _ _ (fun i j => hcon (outer i) (outer j))
      (unitMeet_of_subset_disk hR.le hR₁ (hB.trans hX))).trans hBx
  · have capInc := support_to_cap hab q (y i) (range y) hY
      ((hq i).trans (hin i hi)) (mul_nonneg hk.1 hR.le) hs
    let cover : Fin 5 → ι := Fin.lastCases extra outer
    have hcover : Function.Surjective cover := by
      intro j
      by_cases hj : j∈range outer
      · obtain ⟨l,rfl⟩ := hj
        exact ⟨l.castSucc, by simp [cover]⟩
      · exact ⟨Fin.last 4, by rw [hcard j hj]; exact Fin.lastCases_last⟩
    let u : Fin 5 → Plane := normalize q a b∘y∘cover
    have hu : ∀ j, u j∈cap R ((2/5)*R) := fun j => capInc ⟨y (cover j),⟨cover j,rfl⟩,rfl⟩
    have huEq : range u=normalize q a b '' range y := by
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨_,⟨cover j,rfl⟩,rfl⟩
      · rintro ⟨v,⟨j,rfl⟩,rfl⟩
        obtain ⟨l,rfl⟩ := hcover j
        exact ⟨l,rfl⟩
    have F := five_cap_compare per dual pm mono circle hR hRlt u hu
    rw [huEq,← ballHull_normalize_image q hab (range y),inv q a b (ballHull (range y)) hab] at F
    have hR4 : x∘outer=regular R 4 := funext houter
    rw [hR4,regularRule R 4 hR hRlt (by decide)] at hBx
    norm_num at hBx
    exact F.trans (by simpa [p,mul_comm R] using hBx)

#print axioms five_cap_compare
#print axioms labelled_single_site
end Alexander
