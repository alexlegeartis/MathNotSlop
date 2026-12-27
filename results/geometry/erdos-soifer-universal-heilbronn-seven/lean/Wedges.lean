import Caps
open Set MeasureTheory
noncomputable section
namespace Soifer

section
variable {K : Set Pt}

def joinW (K S : Set Pt) := wedge K ∪ R '' S

private lemma compactW (H : Hex K) {S : Set Pt} (hs : IsCompact S) :
    IsCompact (joinW K S) :=
  H.toBody.wedge.union (hs.image (by rw [R_eq]; exact cont_place _ _ _))

private lemma volW (K S : Set Pt) :
    volume.real (joinW K S) ≤ volume.real (wedge K) + volume.real S :=
  (measureReal_union_le _ _).trans_eq (by rw [volR])

def K1 (K : Set Pt) := turn K
def K2 (K : Set Pt) := turn (K1 K)
def K3 (K : Set Pt) := turn (K2 K)
def K4 (K : Set Pt) := turn (K3 K)
def K5 (K : Set Pt) := turn (K4 K)

private def regions (K : Set Pt) :=
  joinW K (joinW (K1 K) (joinW (K2 K) (joinW (K3 K) (joinW (K4 K) (wedge (K5 K))))))

private theorem cover (K : Set Pt) : K ⊆ regions K := by
  rintro ⟨x,y⟩ hz
  by_cases a : 0 ≤ x ∧ 0 ≤ y
  · exact .inl ⟨hz,a⟩
  by_cases b : 0 ≤ x+y ∧ x ≤ 0
  · have e : R (x+y,-x) = (x,y) := by ext <;> simp [R]
    refine .inr ⟨(x+y,-x), .inl ⟨?_,b.1,neg_nonneg.mpr b.2⟩, e⟩
    exact show R (x+y,-x) ∈ K from e.symm ▸ hz
  by_cases c : 0 ≤ y ∧ x+y ≤ 0
  · have e : R (R (y,-(x+y))) = (x,y) := by ext <;> simp [R]
    refine .inr ⟨_,.inr ⟨(y,-(x+y)),.inl ⟨?_,c.1,neg_nonneg.mpr c.2⟩,rfl⟩,e⟩
    exact show R (R (y,-(x+y))) ∈ K from e.symm ▸ hz
  by_cases d : x ≤ 0 ∧ y ≤ 0
  · have e : R (R (R (-x,-y))) = (x,y) := by ext <;> simp [R]
    refine .inr ⟨_,.inr ⟨_,.inr ⟨(-x,-y),.inl ⟨?_,neg_nonneg.mpr d.1,neg_nonneg.mpr d.2⟩,
      rfl⟩,rfl⟩,e⟩
    exact show R (R (R (-x,-y))) ∈ K from e.symm ▸ hz
  by_cases f : x+y ≤ 0 ∧ 0 ≤ x
  · have e : R (R (R (R (-(x+y),x)))) = (x,y) := by ext <;> simp [R]
    refine .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨(-(x+y),x),.inl ⟨?_,neg_nonneg.mpr f.1,f.2⟩,
      rfl⟩,rfl⟩,rfl⟩,e⟩
    exact show R (R (R (R (-(x+y),x)))) ∈ K from e.symm ▸ hz
  have e : R (R (R (R (R (-y,x+y))))) = (x,y) := by ext <;> simp [R]
  have g : 0 ≤ -y ∧ 0 ≤ x+y := by
    have h : y < 0 := by
      by_contra! h
      have h' : x < 0 := lt_of_not_ge fun z => a ⟨z,h⟩
      exact c ⟨h, le_of_not_gt (fun z => b ⟨z.le,h'.le⟩)⟩
    have hx : 0 ≤ x := le_of_not_gt (fun z => d ⟨z.le,h.le⟩)
    exact ⟨neg_nonneg.mpr h.le,le_of_not_gt (fun z => f ⟨z.le,hx⟩)⟩
  refine .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨(-y,x+y),⟨?_,g⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,e⟩
  exact show R (R (R (R (R (-y,x+y))))) ∈ K from e.symm ▸ hz

private theorem cover_sum (H : Hex K) :
    volume.real K ≤ volume.real (wedge K) + volume.real (wedge (K1 K)) +
    volume.real (wedge (K2 K)) + volume.real (wedge (K3 K)) +
    volume.real (wedge (K4 K)) + volume.real (wedge (K5 K)) := by
  let S5 := wedge (K5 K)
  let S4 := joinW (K4 K) S5
  let S3 := joinW (K3 K) S4
  let S2 := joinW (K2 K) S3
  let S1 := joinW (K1 K) S2
  have hc : IsCompact (regions K) := compactW H (compactW H.next (compactW H.next.next
    (compactW H.next.next.next (compactW H.next.next.next.next
      H.next.next.next.next.next.toBody.wedge))))
  have h := measureReal_mono (cover K) (μ := volume) hc.measure_lt_top.ne
  change volume.real K ≤ volume.real (joinW K S1) at h
  have a := volW K S1
  have b := volW (K1 K) S2
  have c := volW (K2 K) S3
  have d := volW (K3 K) S4
  have e := volW (K4 K) S5
  change volume.real S1 ≤ _ at b
  change volume.real S2 ≤ _ at c
  change volume.real S3 ≤ _ at d
  change volume.real S4 ≤ _ at e
  change volume.real K ≤ _ + volume.real S5
  linarith only [h,a,b,c,d,e]

theorem volume_bound (H : Hex K) : 2*volume.real K ≤ 9 := by
  obtain ⟨p0,h0⟩ := H.support
  obtain ⟨p1,h1⟩ := H.next.support
  obtain ⟨p2,h2⟩ := H.next.next.support
  obtain ⟨p3,h3⟩ := H.next.next.next.support
  obtain ⟨p4,h4⟩ := H.next.next.next.next.support
  obtain ⟨p5,h5⟩ := H.next.next.next.next.next.support
  have h6 : Support (turn (K5 K)) p0 := by
    change Support (turn (turn (turn (turn (turn (turn K)))))) p0
    rwa [turn_six]
  obtain ⟨a0,b0⟩ := cap_bounds h0 h1
  obtain ⟨a1,b1⟩ := cap_bounds h1 h2
  obtain ⟨a2,b2⟩ := cap_bounds h2 h3
  obtain ⟨a3,b3⟩ := cap_bounds h3 h4
  obtain ⟨a4,b4⟩ := cap_bounds h4 h5
  obtain ⟨a5,b5⟩ := cap_bounds h5 h6
  have x := cover_sum H
  unfold K5 K4 K3 K2 K1 at x
  linarith only [x,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,
    wedge_bound h0 h1, wedge_bound h1 h2, wedge_bound h2 h3,
    wedge_bound h3 h4, wedge_bound h4 h5, wedge_bound h5 h6]

/- If the total approaches nine in units of one elementary triangle,
the two separate area bounds on each cap must be nearly equalities. -/
set_option maxHeartbeats 2000000 in
theorem corner_case (H : Hex K)
    (large : 9 - 1/10000000 ≤ 2*volume.real K) :
    (Corner K ∧ Corner (K2 K) ∧ Corner (K4 K)) ∨
    (Corner (K1 K) ∧ Corner (K3 K) ∧ Corner (K5 K)) := by
  obtain ⟨p0,h0⟩ := H.support
  obtain ⟨p1,h1⟩ := H.next.support
  obtain ⟨p2,h2⟩ := H.next.next.support
  obtain ⟨p3,h3⟩ := H.next.next.next.support
  obtain ⟨p4,h4⟩ := H.next.next.next.next.support
  obtain ⟨p5,h5⟩ := H.next.next.next.next.next.support
  have h6 : Support (turn (K5 K)) p0 := by
    change Support (turn (turn (turn (turn (turn (turn K)))))) p0
    rwa [turn_six]
  have total : 3 - 1/10000000 ≤ mass K + mass (K1 K) + mass (K2 K) + mass (K3 K) +
      mass (K4 K) + mass (K5 K) := by
    unfold K5 K4 K3 K2 K1
    have x := cover_sum H
    unfold K5 K4 K3 K2 K1 at x
    linarith only [large,x,wedge_bound h0 h1,wedge_bound h1 h2,wedge_bound h2 h3,
      wedge_bound h3 h4,wedge_bound h4 h5,wedge_bound h5 h6]
  obtain ⟨a0,b0⟩ := cap_bounds h0 h1
  obtain ⟨a1,b1⟩ := cap_bounds h1 h2
  obtain ⟨a2,b2⟩ := cap_bounds h2 h3
  obtain ⟨a3,b3⟩ := cap_bounds h3 h4
  obtain ⟨a4,b4⟩ := cap_bounds h4 h5
  obtain ⟨a5,b5⟩ := cap_bounds h5 h6
  unfold K5 K4 K3 K2 K1 at total ⊢
  rcases le_total (1/2) p0 with e|e
  · left
    refine ⟨near_cap H.toBody h0 h1 ?_ ?_ ?_, near_cap H.next.next.toBody h2 h3 ?_ ?_ ?_,
      near_cap H.next.next.next.next.toBody h4 h5 ?_ ?_ ?_⟩ <;>
      linarith only [total,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,e]
  · right
    refine ⟨near_cap H.next.toBody h1 h2 ?_ ?_ ?_, near_cap H.next.next.next.toBody h3 h4 ?_ ?_ ?_,
      near_cap H.next.next.next.next.next.toBody h5 h6 ?_ ?_ ?_⟩ <;>
      linarith only [total,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,e]

private lemma three_corners (h : Corner K ∧ Corner (K2 K) ∧ Corner (K4 K)) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, 17/2 < br a b c := by
  rcases h with ⟨⟨a,ha,ha₁,ha₂,ha₃,ha₄⟩,⟨b,hb,hb₁,hb₂,hb₃,hb₄⟩,⟨c,hc,hc₁,hc₂,hc₃,hc₄⟩⟩
  refine ⟨a,ha,R (R b),hb,R (R (R (R c))),hc,?_⟩
  have e : br a (R (R b)) (R (R (R (R c)))) =
      (b.1+b.2+a.1)*(c.1+c.2+a.2) - (b.1-a.2)*(c.2-a.1) := by
    simp [br,det,R]; ring
  rw [e]
  have l : 297/100 ≤ b.1+b.2+a.1 := by linarith
  have r : 297/100 ≤ c.1+c.2+a.2 := by linarith
  have s : (b.1-a.2)*(c.2-a.1) ≤ 1/10000 := by
    nlinarith [sq_nonneg (b.1-a.2-(c.2-a.1)),
     mul_nonneg (show 0 ≤ 1/100-(b.1-a.2) by linarith)
       (show 0 ≤ 1/100+(b.1-a.2) by linarith),
     mul_nonneg (show 0 ≤ 1/100-(c.2-a.1) by linarith)
       (show 0 ≤ 1/100+(c.2-a.1) by linarith)]
  linarith [mul_le_mul l r (by norm_num) (by linarith)]

lemma large_triangle (H : Hex K) (large : 9 - 1/10000000 ≤ 2*volume.real K) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, 17/2 < br a b c := by
  rcases corner_case H large with h|h
  · exact three_corners h
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := three_corners (K := turn K) h
  exact ⟨R a,ha,R b,hb,R c,hc,by rw [brR]; exact e⟩

end
end Soifer
