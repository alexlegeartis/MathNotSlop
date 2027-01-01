import Cover
open Set
namespace Honey
theorem raw_interior {p : Raw} {c : Cell} (hp : p∈interior (rawTile c)) :
    let x := p.1-(center c).1;
    let y := p.2-(center c).2;
    -1 < y ∧ y < 1 ∧ -2 < x+y ∧ x+y < 2 ∧ -2 < x-y ∧ x-y < 2 := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have H (z : Raw) (hz : ‖z‖<r) : p+z ∈ rawTile c := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hz
  have hr₂ : 0 ≤ r/2 := by positivity
  have hn₂ : -r/2 ≤ 0 := by linarith
  have Npos : ‖r/2‖<r := by rw [Real.norm_eq_abs,abs_of_nonneg hr₂]; linarith
  have Nneg : ‖-r/2‖<r := by rw [Real.norm_eq_abs,abs_of_nonpos hn₂]; linarith
  have Nzero : ‖(0:ℝ)‖<r := by simpa using hr
  have h₁ := H (r/2,0) (max_lt Npos Nzero)
  have h₂ := H (-r/2,0) (max_lt Nneg Nzero)
  have h₃ := H (0,r/2) (max_lt Nzero Npos)
  have h₄ := H (0,-r/2) (max_lt Nzero Nneg)
  simp only [rawTile,Set.mem_setOf_eq,hex,Prod.fst_add,Prod.snd_add] at h₁ h₂ h₃ h₄
  obtain ⟨a,b,c₁,d,e,f⟩ := h₁
  obtain ⟨a',b',c₂,d',e',f'⟩ := h₂
  obtain ⟨a₃,b₃,c₃,d₃,e₃,f₃⟩ := h₃
  obtain ⟨a₄,b₄,c₄,d₄,e₄,f₄⟩ := h₄
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
theorem raw_disjoint (c d : Cell) (hcd : c≠d) :
    Disjoint (interior (rawTile c)) (interior (rawTile d)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨a,b,h₁,h₂,h₃,h₄⟩ := raw_interior hp
  obtain ⟨e,f,h₅,h₆,h₇,h₈⟩ := raw_interior hq
  have Y : -2 < (center d).2-(center c).2 ∧ (center d).2-(center c).2 < 2 := by
    constructor
    · exact_mod_cast (show (-2:ℝ)<(center d).2-(center c).2 by linarith)
    · exact_mod_cast (show ((center d).2:ℝ)-(center c).2<2 by linarith)
  have P : -4 < ((center d).1+(center d).2)-((center c).1+(center c).2) ∧
      ((center d).1+(center d).2)-((center c).1+(center c).2)<4 := by
    constructor
    · exact_mod_cast (show (-4:ℝ)<((center d).1:ℝ)+(center d).2-((center c).1+(center c).2) by linarith)
    · exact_mod_cast (show ((center d).1:ℝ)+(center d).2-((center c).1+(center c).2)<4 by linarith)
  have M : -4 < ((center d).1-(center d).2)-((center c).1-(center c).2) ∧
      ((center d).1-(center d).2)-((center c).1-(center c).2)<4 := by
    constructor
    · exact_mod_cast (show (-4:ℝ)<((center d).1:ℝ)-(center d).2-((center c).1-(center c).2) by linarith)
    · exact_mod_cast (show ((center d).1:ℝ)-(center d).2-((center c).1-(center c).2)<4 by linarith)
  change -2<d.1+2*d.2-(c.1+2*c.2) ∧ d.1+2*d.2-(c.1+2*c.2)<2 at Y
  change -4<3*d.1+(d.1+2*d.2)-(3*c.1+(c.1+2*c.2)) ∧ 3*d.1+(d.1+2*d.2)-(3*c.1+(c.1+2*c.2))<4 at P
  change -4<3*d.1-(d.1+2*d.2)-(3*c.1-(c.1+2*c.2)) ∧ 3*d.1-(d.1+2*d.2)-(3*c.1-(c.1+2*c.2))<4 at M
  apply hcd
  apply Prod.ext <;> omega
end Honey
