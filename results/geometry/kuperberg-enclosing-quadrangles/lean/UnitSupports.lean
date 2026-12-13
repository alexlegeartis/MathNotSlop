import VerticalSupport

namespace OSP.Kuperberg
open MeasureTheory Set

theorem zero_depth_no_tilt {s α e : ℝ} (he : 0≤e)
    (hs : |s| * max α (1-α) ≤ 0) : s=0 := by
  have hm : 0<max α (1-α) := by
    have h₁ := le_max_left α (1-α)
    have h₂ := le_max_right α (1-α)
    linarith
  by_contra h
  exact (not_lt_of_ge hs) (mul_pos (abs_pos.mpr h) hm)

abbrev Leg := XY → ℝ

theorem all_unit_support_inequalities {K : Set XY} {l r b t E W N S : ℝ}
    (hcv : Convex ℝ K) (hr : 1≤r) (hl : 1≤l) (ht : 1≤t) (hb : 1≤b)
    (hE : |E|≤1) (hW : |W|≤1) (hN : |N|≤1) (hS : |S|≤1)
    (hEr : ((r,E):XY)∈K) (hWl : ((-l,W):XY)∈K)
    (hNt : ((N,t):XY)∈K) (hSb : ((S,-b):XY)∈K)
    (hK : ∀ p∈K, -l≤p.1 ∧ p.1≤r ∧ -b≤p.2 ∧ p.2≤t)
    (hbox : unitSquare ⊆ K) (hf : volume K≠⊤)
    (he : r-1≤(volume (strip K Prod.fst)).toReal)
    (hw : l-1≤(volume (strip K fun p => -p.1)).toReal)
    (hn : t-1≤(volume (strip K Prod.snd)).toReal)
    (hs : b-1≤(volume (strip K fun p => -p.2)).toReal) :
    let U : Leg := fun p => (p.1+l)/(l+r)
    let V : Leg := fun p => (p.2+b)/(b+t)
    (∀ s : ℝ, |s| * max ((E+b)/(b+t)) (1-(E+b)/(b+t)) ≤ (r-1)/(l+r) →
      ∀ p∈K, U p+s*V p ≤ 1+s*((E+b)/(b+t))+2*((volume (strip K Prod.fst)).toReal-(r-1))/(l+r)) ∧
    (∀ s : ℝ, |s| * max ((W+b)/(b+t)) (1-(W+b)/(b+t)) ≤ (l-1)/(l+r) →
      ∀ p∈K, 1-U p+s*V p ≤ 1+s*((W+b)/(b+t))+2*((volume (strip K fun p => -p.1)).toReal-(l-1))/(l+r)) ∧
    (∀ s : ℝ, |s| * max ((N+l)/(l+r)) (1-(N+l)/(l+r)) ≤ (t-1)/(b+t) →
      ∀ p∈K, V p+s*U p ≤ 1+s*((N+l)/(l+r))+2*((volume (strip K Prod.snd)).toReal-(t-1))/(b+t)) ∧
    (∀ s : ℝ, |s| * max ((S+l)/(l+r)) (1-(S+l)/(l+r)) ≤ (b-1)/(b+t) →
      ∀ p∈K, 1-V p+s*U p ≤ 1+s*((S+l)/(l+r))+2*((volume (strip K fun p => -p.2)).toReal-(b-1))/(b+t)) := by
  dsimp only
  have hp : 0<l+r := by linarith
  have hq : 0<b+t := by linarith
  have hb₁ : ((1,1):XY)∈K := hbox (by norm_num [unitSquare])
  have hb₂ : ((1,-1):XY)∈K := hbox (by norm_num [unitSquare])
  have hb₃ : ((-1,1):XY)∈K := hbox (by norm_num [unitSquare])
  have hb₄ : ((-1,-1):XY)∈K := hbox (by norm_num [unitSquare])
  have hfin (f : Leg) : volume (strip K f)≠⊤ :=
    ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  refine ⟨?_,?_,?_,?_⟩
  · intro s htilt ⟨X,Y⟩ hmem
    obtain ⟨_,hX,hYL,hYU⟩ := hK (X,Y) hmem
    by_cases h : 1<r
    · exact normalized_right_support hcv h hl hb ht (abs_le.mp hE).1 (abs_le.mp hE).2
        hX hYL hYU hb₂ hb₁ hEr hmem (hfin Prod.fst) he htilt
    · have h0 : r-1=0 := by linarith
      rw [h0,zero_div] at htilt
      have es : s=0 := zero_depth_no_tilt (e:=0) le_rfl htilt
      rw [es]
      have hd : (X+l)/(l+r)≤1 := (div_le_one hp).mpr (by linarith)
      have hh := div_nonneg (show 0≤2*((volume (strip K Prod.fst)).toReal-(r-1)) by linarith) hp.le
      simp only [zero_mul,add_zero]
      linarith
  · intro s htilt ⟨X,Y⟩ hmem
    obtain ⟨hX,_,hYL,hYU⟩ := hK (X,Y) hmem
    by_cases h : 1<l
    · exact normalized_left_support hcv h hr hb ht (abs_le.mp hW).1 (abs_le.mp hW).2
        hX hYL hYU hb₄ hb₃ hWl hmem (hfin _) hw htilt
    · have h0 : l-1=0 := by linarith
      rw [h0,zero_div] at htilt
      have es : s=0 := zero_depth_no_tilt (e:=0) le_rfl htilt
      rw [es]
      have hd : 0≤(X+l)/(l+r) := div_nonneg (by linarith) hp.le
      have hh := div_nonneg (show 0≤2*((volume (strip K fun p => -p.1)).toReal-(l-1)) by linarith) hp.le
      simp only [zero_mul,add_zero]
      linarith
  · intro s htilt ⟨X,Y⟩ hmem
    obtain ⟨hXL,hXU,_,hY⟩ := hK (X,Y) hmem
    by_cases h : 1<t
    · exact normalized_top_support hcv h hb hl hr (abs_le.mp hN).1 (abs_le.mp hN).2
        hY hXL hXU hb₃ hb₁ hNt hmem (hfin Prod.snd) hn htilt
    · have h0 : t-1=0 := by linarith
      rw [h0,zero_div] at htilt
      have es : s=0 := zero_depth_no_tilt (e:=0) le_rfl htilt
      rw [es]
      have hd : (Y+b)/(b+t)≤1 := (div_le_one hq).mpr (by linarith)
      have hh := div_nonneg (show 0≤2*((volume (strip K Prod.snd)).toReal-(t-1)) by linarith) hq.le
      simp only [zero_mul,add_zero]
      linarith
  · intro s htilt ⟨X,Y⟩ hmem
    obtain ⟨hXL,hXU,hY,_⟩ := hK (X,Y) hmem
    by_cases h : 1<b
    · exact normalized_bottom_support hcv h ht hl hr (abs_le.mp hS).1 (abs_le.mp hS).2
        hY hXL hXU hb₄ hb₂ hSb hmem (hfin _) hs htilt
    · have h0 : b-1=0 := by linarith
      rw [h0,zero_div] at htilt
      have es : s=0 := zero_depth_no_tilt (e:=0) le_rfl htilt
      rw [es]
      have hd : 0≤(Y+b)/(b+t) := div_nonneg (by linarith) hq.le
      have hh := div_nonneg (show 0≤2*((volume (strip K fun p => -p.2)).toReal-(b-1)) by linarith) hq.le
      simp only [zero_mul,add_zero]
      linarith

#print axioms all_unit_support_inequalities
end OSP.Kuperberg
