import PlaneCover
import PartitionWeights

namespace OSP.Furedi

def unitDisk (x : XY) : Prop := x.1^2+x.2^2 ≤ 1

/-- Precisely the orientation/translation of Fekete et al., Lemma 3.4, used here. -/
def FeketeSmallRect : Prop :=
  ∀ (w h : ℝ) (rs : List ℝ), 0 < w → 0 < h →
    (∀ r ∈ rs, 0 ≤ r ∧ r ≤ (3:ℝ)/8*min w h) →
    (61:ℝ)/100*w*h ≤ (rs.map (·^2)).sum →
    Coverable rs (rectShape w h)

theorem eight_eq {α : Type} (ls : List α) (h : ls.length = 8) :
    ∃ a b c d e f g k : α, ls = [a,b,c,d,e,f,g,k] := by
  rcases ls with _|⟨a,ls⟩
  · simp at h
  rcases ls with _|⟨b,ls⟩
  · simp at h
  rcases ls with _|⟨c,ls⟩
  · simp at h
  rcases ls with _|⟨d,ls⟩
  · simp at h
  rcases ls with _|⟨e,ls⟩
  · simp at h
  rcases ls with _|⟨f,ls⟩
  · simp at h
  rcases ls with _|⟨g,ls⟩
  · simp at h
  rcases ls with _|⟨k,ls⟩
  · simp at h
  cases ls with
  | nil => exact ⟨a,b,c,d,e,f,g,k,rfl⟩
  | cons x ls => simp at h

theorem central_cover (r : ℝ) : Coverable [r] (fun p => p.1^2+p.2^2 ≤ r^2) := by
  refine ⟨[⟨(0,0),r⟩],rfl,?_⟩
  intro p hp
  exact ⟨⟨(0,0),r⟩,by simp,by simpa [sqdist] using hp⟩

theorem annular_cover (fekete : FeketeSmallRect) (r0 r2 w h : ℝ) (rs : List ℝ)
    (h0 : 0 ≤ r0) (h1 : r0 ≤ 1) (h2 : 0 ≤ r2)
    (hw : (23:ℝ)/30 ≤ w) (hh : 1-(12:ℝ)/13*r0 ≤ h)
    (hw2 : (8:ℝ)/3*r2 ≤ w) (hh2 : (8:ℝ)/3*r2 ≤ h)
    (h_rs : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ r2)
    (budget : 8*((61:ℝ)/100*w*h)+7*r2^2 ≤ (rs.map (·^2)).sum) :
    Coverable (r0::rs) unitDisk := by
  let B : ℝ := (61:ℝ)/100*w*h
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < h := by linarith
  have hB : 0 ≤ B := by positivity
  obtain ⟨packs,hp,hflat,hbudget⟩ := split_radii rs 7 B (r2^2) hB (sq_nonneg _)
    (by intro r hr
        have h := h_rs r hr
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (add_nonneg h.1 h2)])
    (by norm_num [B] at *; linarith)
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,hpacks⟩ := eight_eq packs hp
  let cut : Bool → Bool → Bool → List ℝ := fun a b d =>
    if a then if b then if d then p7 else p6 else if d then p5 else p4
    else if b then if d then p3 else p2 else if d then p1 else p0
  have hm : ∀ a b d : Bool, cut a b d ∈ packs := by
    rw [hpacks]; intro a b d; cases a <;> cases b <;> cases d <;> simp [cut]
  have hrect : ∀ a b d : Bool, Coverable (cut a b d) (rectShape w h) := by
    intro a b d
    obtain ⟨hweight,hsub⟩ := hbudget _ (hm a b d)
    apply fekete w h _ hw0 hh0 _ hweight
    intro r hr
    obtain ⟨hr0,hr2⟩ := h_rs r (hsub r hr)
    refine ⟨hr0,?_⟩
    have hrx : (8:ℝ)/3*r2 ≤ min w h := le_min hw2 hh2
    linarith
  have annulus := annular_from_boxes r0 w h h0 hw hh cut hrect
  rw [hpacks] at hflat
  have annulus' : Coverable rs (fun z => r0^2 ≤ z.1^2+z.2^2 ∧ z.1^2+z.2^2 ≤ 1) := by
    simpa [cut,← hflat, List.flatten_cons] using annulus
  refine ((central_cover r0).or annulus').mono ?_
  intro z hz
  by_cases hh : z.1^2+z.2^2 ≤ r0^2
  · exact Or.inl hh
  · exact Or.inr ⟨le_of_lt (lt_of_not_ge hh), hz⟩

#print axioms annular_cover
end OSP.Furedi
