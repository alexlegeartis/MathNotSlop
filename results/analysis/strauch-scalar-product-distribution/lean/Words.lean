import Recurrence

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def cell (j : ℕ) : Set ℝ := Ioo (j:ℝ) ((j:ℝ)+1)
def mid (j : ℕ) : ℝ := (j:ℝ)+1/2
theorem mid_mem (j : ℕ) : mid j ∈ cell j := by
  unfold mid cell; constructor <;> linarith
theorem cell_pos (j : ℕ) {x : ℝ} (hx : x ∈ cell j) : 0 < x :=
  (show 0 ≤ (j:ℝ) by positivity).trans_lt hx.1

theorem no_integer_in_cell (j a : ℕ) (x : ℝ) (hx : x ∈ cell j) :
    x - (a:ℝ) ≠ 0 := by
  intro he
  have heq : x = (a:ℝ) := sub_eq_zero.mp he
  have h1 := hx.1; have h2 := hx.2
  rw [heq] at h1 h2
  have h : j < a := by exact_mod_cast h1
  have hh : (a:ℝ) < ((j+1:ℕ):ℝ) := by simpa using h2
  have h' : a < j+1 := by exact_mod_cast hh
  omega

theorem uIcc_sub_cell (j : ℕ) {x y : ℝ} (hx : x ∈ cell j) (hy : y ∈ cell j) :
    uIcc x y ⊆ cell j := by
  intro t ht
  exact ⟨(lt_min hx.1 hy.1).trans_le ht.1,ht.2.trans_lt (max_lt hx.2 hy.2)⟩

/-- Ordinary finite iterated logarithmic integrals, based at an interior
    midpoint. Letters are integers, excluding all poles on the open cell. -/
def wordEval (b : ℝ) : List ℕ → ℝ → ℝ
  | [] => fun _ => 1
  | a::w => fun x => ∫ t in b..x, wordEval b w t / (t-(a:ℝ))

theorem word_cont (b : ℝ) (j : ℕ) (hb : b ∈ cell j) (w : List ℕ) :
    ContinuousOn (wordEval b w) (cell j) := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
    have hcont : ContinuousOn (fun t => wordEval b w t / (t-(a:ℝ))) (cell j) :=
      ih.div (continuous_id.sub continuous_const).continuousOn (no_integer_in_cell j a)
    intro x hx
    have hInt : IntervalIntegrable (fun t => wordEval b w t/(t-(a:ℝ))) volume b x :=
      (hcont.mono (uIcc_sub_cell j hb hx)).intervalIntegrable
    have hn : cell j ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hmeas : StronglyMeasurableAtFilter (fun t => wordEval b w t/(t-(a:ℝ))) (𝓝 x) :=
      hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hd := intervalIntegral.integral_hasDerivAt_right hInt hmeas
      ((hcont x hx).continuousAt hn)
    exact hd.continuousAt.continuousWithinAt

theorem word_deriv (b x : ℝ) (j a : ℕ) (hb : b ∈ cell j) (hx : x ∈ cell j) (w : List ℕ) :
    HasDerivAt (wordEval b (a::w)) (wordEval b w x/(x-(a:ℝ))) x := by
  have hcont : ContinuousOn (fun t => wordEval b w t/(t-(a:ℝ))) (cell j) :=
    (word_cont b j hb w).div (continuous_id.sub continuous_const).continuousOn (no_integer_in_cell j a)
  have hi : IntervalIntegrable (fun t => wordEval b w t/(t-(a:ℝ))) volume b x :=
    (hcont.mono (uIcc_sub_cell j hb hx)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx) ((hcont x hx).continuousAt (Ioo_mem_nhds hx.1 hx.2))

abbrev Terms := List (ℝ × List ℕ)
def evalTerms (b : ℝ) (L : Terms) (x : ℝ) : ℝ :=
  (L.map fun c => c.1 * wordEval b c.2 x).sum

def Good (m : ℕ) (L : Terms) : Prop :=
  ∀ c ∈ L, c.2.length ≤ m ∧ ∀ a ∈ c.2, a < m

def scaled (c : ℝ) (L : Terms) : Terms := L.map (fun p => (c*p.1,p.2))
def pref (a : ℕ) (L : Terms) : Terms := L.map (fun p => (p.1,a::p.2))
def shifted (L : Terms) : Terms := L.map (fun p => (p.1,p.2.map (·+1)))

theorem eval_append (b : ℝ) (L M : Terms) (x : ℝ) :
    evalTerms b (L++M) x = evalTerms b L x + evalTerms b M x := by
  simp [evalTerms]

theorem eval_scaled (b c : ℝ) (L : Terms) (x : ℝ) :
    evalTerms b (scaled c L) x = c * evalTerms b L x := by
  induction L with
  | nil => simp [evalTerms,scaled]
  | cons p L ih =>
    simp [evalTerms,scaled] at ih ⊢
    rw [ih]
    ring

theorem eval_cont (b : ℝ) (j : ℕ) (hb : b ∈ cell j) (L : Terms) :
    ContinuousOn (evalTerms b L) (cell j) := by
  induction L with
  | nil => exact continuousOn_const
  | cons c L ih =>
    exact (continuousOn_const.mul (word_cont b j hb c.2)).add ih

theorem eval_pref (b x : ℝ) (j a : ℕ) (hb : b ∈ cell j) (hx : x ∈ cell j) (L : Terms) :
    evalTerms b (pref a L) x = ∫ t in b..x, evalTerms b L t / (t-(a:ℝ)) := by
  induction L with
  | nil => simp [evalTerms,pref]
  | cons c L ih =>
    have hi₁ : IntervalIntegrable (fun t => c.1 * (wordEval b c.2 t / (t-(a:ℝ)))) volume b x := by
      exact ((continuousOn_const.mul ((word_cont b j hb c.2).div
        (continuous_id.sub continuous_const).continuousOn (no_integer_in_cell j a))).mono
          (uIcc_sub_cell j hb hx)).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun t => evalTerms b L t/(t-(a:ℝ))) volume b x :=
      (((eval_cont b j hb L).div (continuous_id.sub continuous_const).continuousOn
        (no_integer_in_cell j a)).mono (uIcc_sub_cell j hb hx)).intervalIntegrable
    have heq : (fun t => evalTerms b (c::L) t/(t-(a:ℝ))) =
      fun t => c.1*(wordEval b c.2 t/(t-(a:ℝ))) + evalTerms b L t/(t-(a:ℝ)) := by
      funext t
      simp only [evalTerms,List.map_cons,List.sum_cons,add_div]
      ring
    rw [heq,intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul,← ih]
    rfl

theorem word_shift (b x : ℝ) (w : List ℕ) :
    wordEval (b+1) (w.map (·+1)) (x+1) = wordEval b w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,wordEval]
    rw [← intervalIntegral.integral_comp_add_right (fun t => wordEval (b+1) (List.map (·+1) w) t/(t-((a+1:ℕ):ℝ))) 1]
    apply intervalIntegral.integral_congr
    intro t ht
    change wordEval (b+1) (w.map (·+1)) (t+1) / (t+1-((a+1:ℕ):ℝ)) =
      wordEval b w t / (t-(a:ℝ))
    rw [ih t]
    congr 1
    push_cast
    ring

theorem eval_shift (b x : ℝ) (L : Terms) :
    evalTerms (b+1) (shifted L) (x+1) = evalTerms b L x := by
  unfold evalTerms shifted
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  change c.1 * wordEval (b+1) (c.2.map (·+1)) (x+1) = c.1 * wordEval b c.2 x
  rw [word_shift]

theorem good_const (m : ℕ) (c : ℝ) : Good m [(c,[])] := by
  simp [Good]
theorem good_nil (m : ℕ) : Good m [] := by simp [Good]
theorem good_mono {m n : ℕ} (h : m ≤ n) {L : Terms} (hL : Good m L) : Good n L := by
  intro c hc
  exact ⟨(hL c hc).1.trans h,fun a ha => ((hL c hc).2 a ha).trans_le h⟩
theorem good_append {m : ℕ} {L M : Terms} (hL : Good m L) (hM : Good m M) :
    Good m (L++M) := by
  intro c hc
  rcases List.mem_append.1 hc with h|h
  · exact hL c h
  · exact hM c h
theorem good_scaled {m : ℕ} {L : Terms} (hL : Good m L) (c : ℝ) : Good m (scaled c L) := by
  rintro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
  exact hL q hq
theorem good_pref0 {m : ℕ} {L : Terms} (hL : Good m L) : Good (m+1) (pref 0 L) := by
  rintro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
  refine ⟨by simpa using Nat.succ_le_succ (hL q hq).1,?_⟩
  intro a ha
  rcases List.mem_cons.1 ha with h|h
  · simp [h]
  · exact Nat.lt_succ_of_lt ((hL q hq).2 a h)

theorem good_shifted {m : ℕ} {L : Terms} (hL : Good m L) :
    ∀ c ∈ shifted L, c.2.length ≤ m ∧ ∀ a ∈ c.2, a < m+1 := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hc
  refine ⟨by simpa using (hL q hq).1,?_⟩
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha
  exact Nat.succ_lt_succ ((hL q hq).2 u hu)

end
end Strauch
