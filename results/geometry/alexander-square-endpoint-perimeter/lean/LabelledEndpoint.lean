import CapPerimeter
import Mathlib.Data.Finset.Max
open Set
namespace Alexander

def Contract {ι : Type} (x y : ι → Plane) : Prop :=
  ∀ i j, distSq (y i) (y j) ≤ distSq (x i) (x j)

def unitMeet (X : Set Plane) : Set Plane := {q | X⊆disk q 1}

/-- Kirszbraun's one-point extension theorem. -/
def OnePointExtension : Prop :=
  ∀ (ι : Type) [Fintype ι] (x y : ι → Plane) (o : Plane),
    Contract x y → ∃ q, ∀ i, distSq (y i) q ≤ distSq (x i) o

/-- Bezdek–Connelly–Csikós, section 3, using their dual identity to write the hull form. -/
def FourDiskRule (per : Set Plane → ℝ) : Prop :=
  ∀ (x y : Fin 4 → Plane), Contract x y → (unitMeet (range x)).Nonempty →
    per (ballHull (range y)) ≤ per (ballHull (range x))

/-- Bezdek–Connelly–Csikós, Corollary 1, equal unit radii. -/
def DualRule (per : Set Plane → ℝ) : Prop :=
  ∀ S : Set Plane, S.Finite → S.Nonempty → (unitMeet S).Nonempty →
    per (unitMeet S) + per (ballHull S) = 2*Real.pi

noncomputable def regular (R : ℝ) (m : ℕ) (i : Fin m) : Plane :=
  (R*Real.cos (2*Real.pi*(i:ℕ)/m),R*Real.sin (2*Real.pi*(i:ℕ)/m))

/-- Standard chord/arc length and cyclic ball-hull perimeter rule, for regular polygons. -/
def RegularPolygonRule (per : Set Plane → ℝ) : Prop :=
  ∀ (R : ℝ) (m : ℕ), 0<R → R<1 → 3≤m →
    per (ballHull (range (regular R m))) = 2*m*Real.arcsin (R*Real.sin (Real.pi/m))

theorem regular_disk {R : ℝ} {m : ℕ} (i : Fin m) : regular R m i ∈ disk (0,0) R := by
  change distSq (regular R m i) (0,0)≤R^2
  simp only [regular,distSq,sub_zero]
  nlinarith only [congrArg (fun t : ℝ => R^2*t) (Real.sin_sq_add_cos_sq (2*Real.pi*(i:ℕ)/m))]

theorem square_unit_east : regular 1 4 0 = (1,0) := by
  simp [regular]

theorem square_unit_west : regular 1 4 2 = (-1,0) := by
  unfold regular
  norm_num
  rw [show 2*Real.pi*2/4=Real.pi by ring]
  simp

theorem unitMeet_of_subset_disk {S : Set Plane} {q : Plane} {R : ℝ} (h₀ : 0≤R) (h₁ : R≤1)
    (h : S⊆disk q R) : (unitMeet S).Nonempty := by
  exact ⟨q,fun x hx => (h hx).trans (pow_le_pow_left₀ h₀ h₁ 2)⟩

theorem hull_of_inside {A B : Set Plane} (h₁ : A⊆B) (h₂ : B⊆ballHull A) :
    ballHull B = ballHull A := by
  apply Subset.antisymm
  · rw [← ballHull_idem A]
    exact ballHull_mono h₂
  · exact ballHull_mono h₁

theorem disk_strict_support {z v q : Plane} (hw : v∉disk z 1) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ ∀ x∈disk z 1,
      a*(v.1-q.1)+b*(v.2-q.2)<a*(x.1-q.1)+b*(x.2-q.2) := by
  let L := Real.sqrt (distSq v z)
  have hd : 1 < distSq v z := by
    change ¬distSq v z≤1^2 at hw
    simpa using lt_of_not_ge hw
  have hL₀ : 0≤L := Real.sqrt_nonneg _
  have hL₂ : L^2=distSq v z := Real.sq_sqrt (by linarith)
  have hL : 1<L := (sq_lt_sq₀ (by norm_num) hL₀).1 (by rw [hL₂]; norm_num; exact hd)
  have hLne : L≠0 := by linarith
  refine ⟨(z.1-v.1)/L,(z.2-v.2)/L,?_,?_⟩
  · field_simp [hLne]
    simp only [distSq] at hL₂
    nlinarith only [hL₂]
  · intro x hx
    change distSq x z≤1^2 at hx
    let d := (v.1-z.1)*(x.1-z.1)+(v.2-z.2)*(x.2-z.2)
    have hdd : |d|≤L := by
      apply (sq_le_sq₀ (abs_nonneg _) hL₀).1
      rw [sq_abs,hL₂]
      calc
        d^2 ≤ distSq v z * distSq x z := by
          simp only [d,distSq]
          nlinarith only [sq_nonneg ((v.1-z.1)*(x.2-z.2)-(v.2-z.2)*(x.1-z.1))]
        _ ≤ distSq v z := by
          simpa using mul_le_mul_of_nonneg_left hx (show 0≤distSq v z by linarith)
    have hStrict : d < L^2 := by
      have ht := mul_lt_mul_of_pos_right hL (show 0<L by linarith)
      nlinarith only [le_abs_self d,hdd,ht]
    simp only [d,distSq] at hStrict hL₂
    have H := (div_lt_div_iff_of_pos_right (show 0<L by linarith) (a :=
         (z.1-v.1)*(v.1-q.1)+(z.2-v.2)*(v.2-q.2)) (b :=
         (z.1-v.1)*(x.1-q.1)+(z.2-v.2)*(x.2-q.2))).2 (by nlinarith only [hStrict,hL₂])
    simpa only [add_div,div_mul_eq_mul_div] using H

theorem outer_subset_or_inner_support {ι : Type} [Fintype ι] (y : ι → Plane)
    (outer : Fin 4 → ι) (q : Plane) :
    range y ⊆ ballHull (range (y∘outer)) ∨
    ∃ i : ι, i∉range outer ∧ ∃ a b : ℝ, a^2+b^2=1 ∧
      ∀ x∈range y, a*((y i).1-q.1)+b*((y i).2-q.2) ≤ a*(x.1-q.1)+b*(x.2-q.2) := by
  classical
  by_cases H : range y ⊆ ballHull (range (y∘outer))
  · exact Or.inl H
  · right
    obtain ⟨v,hv,hbad⟩ := Set.not_subset.1 H
    change ¬∀ z, range (y∘outer)⊆disk z 1 → v∈disk z 1 at hbad
    push Not at hbad
    obtain ⟨z,hcovers,hout⟩ := hbad
    obtain ⟨a,b,hab,hsep⟩ := disk_strict_support (q := q) hout
    let F (i : ι) := a*((y i).1-q.1)+b*((y i).2-q.2)
    obtain ⟨j,rfl⟩ := hv
    have hn : (Finset.univ : Finset ι).Nonempty := ⟨j,Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ F hn
    refine ⟨i,?_,a,b,hab,?_⟩
    · rintro ⟨l,rfl⟩
      exact (not_lt_of_ge (hi _ (Finset.mem_univ j))) (hsep _ (hcovers ⟨l,rfl⟩))
    · rintro _ ⟨j,rfl⟩
      exact hi _ (Finset.mem_univ j)

theorem labelled_three_rows {ι : Type} [Fintype ι] (per : Set Plane → ℝ)
    (kirsz : OnePointExtension) (four : FourDiskRule per) (dual : DualRule per)
    (regularRule : RegularPolygonRule per) (rule : JoinedSegmentsRule per)
    (inv : ∀ q a b S, a^2+b^2=1 → per (normalize q a b '' S)=per S)
    (mono : BoundedPerimeterMono per) (x y : ι → Plane) (outer : Fin 4 → ι)
    {R k : ℝ} (hR : 0<R) (hR₁ : R≤1)
    (houter : ∀ i, x (outer i) = regular R 4 i)
    (hin : ∀ i∉range outer, x i ∈ disk (0,0) (k*R))
    (hcon : Contract x y)
    (hcases : k=29/100 ∨ (k=2/5 ∧ 9/10≤R) ∨ (k=9/20 ∧ 99/100≤R)) :
    per (unitMeet (range x)) ≤ per (unitMeet (range y)) := by
  classical
  have hk : 0≤k ∧ k<1 := by rcases hcases with h | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> norm_num
  have hX : range x ⊆ disk (0,0) R := by
    rintro _ ⟨i,rfl⟩
    by_cases H : i∈range outer
    · obtain ⟨j,rfl⟩ := H
      rw [houter]; exact regular_disk _
    · exact (hin i H).trans (pow_le_pow_left₀ (mul_nonneg hk.1 hR.le)
        (by simpa using mul_le_mul_of_nonneg_right hk.2.le hR.le : k*R≤R) 2)
  obtain ⟨q,hq⟩ := kirsz ι x y (0,0) hcon
  have hY : range y ⊆ disk q R := by
    rintro _ ⟨i,rfl⟩
    exact (hq i).trans (hX ⟨i,rfl⟩)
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
  · refine supported_compare per rule inv mono hR hR₁ hk.1 hk.2 hab q (y i) _ _ hY
      ((hq i).trans (hin i hi)) hs ?_ hcases
    have F : x∘outer=regular R 4 := funext houter
    rw [F,regularRule R 4 hR hRlt (by decide)] at hBx
    norm_num at hBx
    simpa [p,mul_comm R] using hBx

#print axioms outer_subset_or_inner_support
#print axioms labelled_three_rows
end Alexander
