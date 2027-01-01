import Scenarios
import Fair
import Reach
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

/-- The good histories, stopped at the first motif completion. -/
abbrev History (m:Model A) := {w:List A // m.good w}
noncomputable def next {m:Model A} (w:History m) (a:A) : History m := by
  classical
  exact if h:m.live w.val then ⟨w.val++[a],good_append_single h a⟩ else w
lemma next_live {m:Model A} {w:History m} (h:m.live w.val) (a:A) :
    next w a=⟨w.val++[a],good_append_single h a⟩ := by
  classical
  simp [next,h]

def emptyHistory (m:Model A) : History m := ⟨[],live_good (live_nil m)⟩

lemma history_reach (m:Model A) (P:History m→Prop)
    (terminal:∀ w, ¬m.live w.val → P w)
    (back:∀ w,m.live w.val → (∃ a, P (next w a)) → P w) : ∀ w,P w := by
  intro w
  apply reach_good m (fun w => ∀ h:m.good w,P ⟨w,h⟩) ?_ ?_ w.val w.property
  · intro v hg hl hh; exact terminal ⟨v,hh⟩ hl
  · intro v hl ⟨a,ha⟩ hv
    apply back ⟨v,hv⟩ hl
    exact ⟨a,by rw [next_live hl]; exact ha _⟩

/-- Normalized total signed capital. It is well-defined for any finite word;
the actual game restricts to good histories. -/
def capital {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) (y:Scenario m r→ℝ) (w:List A) : ℝ :=
  ∑ j, overlap π α j.val (w.map some) * y j

@[simp] lemma capital_nil {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) (y:Scenario m r→ℝ) :
    capital π α y []=0 := by simp [capital,overlap]

lemma capital_truncate {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) (y:Scenario m r→ℝ) (w:List A) :
    capital π α y w=capital π α y (w.drop (w.length-m.maxLen)) := by
  unfold capital
  apply Finset.sum_congr rfl
  intro j hj
  rw [overlap_suffix_if_length _ m.maxLen (scenario_len j),List.length_map,←List.map_drop]

lemma capital_finite {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) (y:Scenario m r→ℝ) :
    (Set.range (fun w:History m=>capital π α y w.val)).Finite := by
  apply ((shortFinite (A:=A) m.maxLen).image (capital π α y)).subset
  rintro t ⟨w,rfl⟩
  refine ⟨w.val.drop (w.val.length-m.maxLen),?_,(capital_truncate π α y w.val).symm⟩
  change (w.val.drop (w.val.length-m.maxLen)).length≤m.maxLen
  simp; omega

/-- In a live history no team can have completed a nonzero match. -/
lemma noComplete_live {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool}
    {w:List A} (h:m.live w) (j:Scenario m r) : NoComplete π (w.map some) j.val := by
  intro u hu hlen
  apply pay_zero_of_not_fits hp
  intro hfit
  have he:=suffix_drop_eq hu
  rw [List.length_map,←List.map_drop] at he
  let v:=w.drop (w.length-u.length)
  change u=v.map some at he
  have hlenv:v.length=(representative j).length := by
    rw [rep_length]
    rw [he,List.length_map] at hlen
    exact hlen
  have hfit' : Fits (v.map some) (m.template r (representative j)) := by rwa [he,←rep_template j] at hfit
  have hm:=full_match_motif (rep_motif j) hfit' hlenv
  exact h v (w.length-u.length) hm (at_drop_self w _ (Nat.sub_le _ _))

lemma capital_average {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (α:ℝ) (y:Scenario m r→ℝ) (w:History m) (hl:m.live w.val) :
    ∑ a,π a*capital π α y (next w a).val = α⁻¹*capital π α y w.val + ∑ j,y j := by
  calc
    _ = ∑ a,∑ j, (π a*overlap π α j.val (w.val.map some++[some a]))*y j := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [next_live hl,capital,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [List.map_append,List.map_cons,List.map_nil]; ring
    _ = ∑ j, (α⁻¹*overlap π α j.val (w.val.map some)+1)*y j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_mul,overlap_average hp hone α j.val (scenario_nonempty j) _ (noComplete_live hp hl j)]
    _ = _ := by
      unfold capital
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj; ring

lemma capital_terminal {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool}
    (hr:m.allowed r) (α:ℝ) (y:Scenario m r→ℝ)
    (ker:∀ i,∑ j,overlapMatrix π α i j*y j=0)
    (w:History m) (hl:¬m.live w.val) : capital π α y w.val=0 := by
  obtain ⟨E,hE,hgood,H⟩:=terminal_row hp α hr w.property hl
  let i:Scenario m r:=⟨m.template r E,⟨E,hE,hgood,rfl⟩⟩
  have he:=ker i
  unfold capital
  rw [←he]
  apply Finset.sum_congr rfl
  intro j hj
  unfold overlapMatrix
  rw [←rep_template j,H (representative j) (rep_motif j)]

/-- The normalized max principle, first for nonnegative drift, then for
both signs. Full support of the alphabet supplies strict propagation. -/
theorem capital_zero {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) (y:Scenario m r→ℝ)
    (ker:∀ i,∑ j,overlapMatrix π α i j*y j=0) : ∀ w, m.good w→capital π α y w=0 := by
  let C:History m→ℝ:=fun w=>capital π α y w.val
  let D:ℝ:=∑ j,y j
  have cp:(Set.range C).Finite :=capital_finite π α y
  have np:(Set.range (fun w=>-C w)).Finite := by
    apply (cp.image (fun x:ℝ=>-x)).subset
    rintro z ⟨w,rfl⟩
    exact ⟨C w,Set.mem_range_self w,rfl⟩
  have cz:C (emptyHistory m)=0:=capital_nil π α y
  have havg:∀ w,m.live w.val→∑ a,π a*C (next w a)=α⁻¹*C w+D:=
    fun w h=>capital_average hp hone α y w h
  have dead:∀ w,¬m.live w.val→C w=0:=capital_terminal hp hr α y ker
  have hreach:∀ P:History m→Prop,(∀ s,¬m.live s.val→P s)→
      (∀ s,¬¬m.live s.val→(∃ a,P (next s a))→P s)→∀ s,P s := by
    intro P h1 h2
    exact history_reach m P h1 (fun s hs h=>h2 s (not_not_intro hs) h)
  have haInv:1≤α⁻¹ := (one_le_inv₀ ha).2 ha1
  have posBound (hd:0≤D) : ∀ w,C w≤0 := by
    apply maxPrinciple π hp hone C cp ⟨emptyHistory m,cz⟩ next (fun w=>¬m.live w.val) dead hreach
    intro w hl hc
    rw [havg w (not_not.mp hl)]
    have he := mul_le_mul_of_nonneg_right haInv hc.le
    linarith
  have negBound (hd:D≤0) : ∀ w,-C w≤0 := by
    apply maxPrinciple π hp hone (fun w=>-C w) np ⟨emptyHistory m,by rw [cz,neg_zero]⟩
      next (fun w=>¬m.live w.val) (fun w h=>by rw [dead w h,neg_zero]) hreach
    intro w hl hc
    have H : ∑ a,π a*(-C (next w a)) = -(α⁻¹*C w+D) := by
      simp only [mul_neg,Finset.sum_neg_distrib,havg w (not_not.mp hl)]
    rw [H]
    have he := mul_le_mul_of_nonneg_right haInv hc.le
    linarith
  have hd:D=0 := by
    rcases le_total 0 D with hpD|hnD
    · have hB:=posBound hpD
      have H:=havg (emptyHistory m) (live_nil m)
      rw [cz,mul_zero,zero_add] at H
      have hsum:∑ a,π a*C (next (emptyHistory m) a)≤0 :=
        Finset.sum_nonpos (fun a ha=>mul_nonpos_of_nonneg_of_nonpos (hp a).le (hB _))
      linarith
    · have hB:=negBound hnD
      have H:=havg (emptyHistory m) (live_nil m)
      rw [cz,mul_zero,zero_add] at H
      have hsum:0≤∑ a,π a*C (next (emptyHistory m) a) :=
        Finset.sum_nonneg (fun a ha=>mul_nonneg (hp a).le (by linarith [hB (next (emptyHistory m) a)]))
      linarith
  intro w hw
  exact le_antisymm (posBound (by rw [hd]) ⟨w,hw⟩) (by linarith [negBound (by rw [hd]) ⟨w,hw⟩])

end
end Poz
