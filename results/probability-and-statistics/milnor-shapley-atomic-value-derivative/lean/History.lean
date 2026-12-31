import Atomic

namespace MS
open Set Filter
open scoped Topology
noncomputable section

/-- Both players observe the entire finite history and current state.
True means the first action; the list stores past moves most recent first. -/
abbrev Move := Bool × Bool
abbrev History := List Move
abbrev Policy := History → ℝ → Prob

/-- Finite expectations, by conditioning on each independently randomized
pair of actions. The absorbed state is held fixed. This definition represents
all history-dependent behavioral strategies, not just Markov strategies. -/
def expected (P : Param) (p q : Policy) : ℕ → History → ℝ → (ℝ→ℝ) → ℝ
  | 0, _, x, f => f x
  | n+1, h, x, f =>
    if Interior P x then
      mix (p h x).val (q h x).val
        (expected P p q n ((true,true)::h) (x+1) f)
        (expected P p q n ((true,false)::h) (x-P.d) f)
        (expected P p q n ((false,true)::h) (x-P.a) f)
        (expected P p q n ((false,false)::h) (x+1) f)
    else f x

theorem expected_mono (P : Param) (p q : Policy) (n : ℕ)
    (f g : ℝ→ℝ) (hfg : ∀ x, f x≤g x) (h : History) (x : ℝ) :
    expected P p q n h x f≤expected P p q n h x g := by
  induction n generalizing h x with
  | zero => exact hfg x
  | succ n ih =>
    simp only [expected]
    split_ifs
    · exact mix_mono (p h x).property.1 (p h x).property.2 (q h x).property.1 (q h x).property.2
        (ih _ _) (ih _ _) (ih _ _) (ih _ _)
    · exact hfg x

theorem expected_const (P : Param) (p q : Policy) (n : ℕ) (h : History) (x c : ℝ) :
    expected P p q n h x (fun _=>c)=c := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [expected]; split_ifs <;> simp [ih]

theorem expected_sub (P : Param) (p q : Policy) (n : ℕ) (f g : ℝ→ℝ)
    (h : History) (x : ℝ) : expected P p q n h x (fun y=>f y-g y) =
      expected P p q n h x f-expected P p q n h x g := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [expected]; split_ifs <;> simp [ih,mix_sub]

theorem expected_add (P : Param) (p q : Policy) (n : ℕ) (f g : ℝ→ℝ)
    (h : History) (x : ℝ) : expected P p q n h x (fun y=>f y+g y) =
      expected P p q n h x f+expected P p q n h x g := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [expected]; split_ifs <;> simp [ih,mix_add]

theorem expected_outside (P : Param) (p q : Policy) (n : ℕ) (h : History) (x : ℝ)
    (hx : ¬ Interior P x) (f : ℝ→ℝ) : expected P p q n h x f=f x := by
  cases n <;> simp [expected,hx]

/-- At each active state the local policy uses the exact balancing action. -/
def localPolicy (P : Param) (s : Bool) : Policy :=
  fun _ x => ⟨localP P s x,local_mem P s x⟩

def policies (P : Param) (s : Bool) (opp : Policy) : Policy × Policy :=
  if s then (localPolicy P true,opp) else (opp,localPolicy P false)

def run (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History)
    (x : ℝ) (f : ℝ→ℝ) : ℝ :=
  expected P (policies P s opp).1 (policies P s opp).2 n h x f

/-- Local strategies preserve the value expectation at every horizon,
against arbitrary policies depending on the entire history. -/
theorem run_w (P : Param) (s : Bool) (opp : Policy) (n : ℕ) (h : History) (x : ℝ) :
    run P s opp n h x (w P)=w P x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : Interior P x
    · have hp := ih ((true,true)::h) (x+1)
      have hq := ih ((true,false)::h) (x-P.d)
      have hf := ih ((false,true)::h) (x-P.a)
      have hg := ih ((false,false)::h) (x+1)
      unfold run at hp hq hf hg ⊢
      rw [expected,if_pos hx,hp,hq,hf,hg]
      cases s
      · change mix (opp h x).val (localP P false x) _ _ _ _ = _
        have hh := E_w P false (opp h x).val x
        change evalStep P (opp h x).val (localP P false x) (w P) x = _ at hh
        rw [evalStep,if_pos hx] at hh
        exact hh
      · change mix (localP P true x) (opp h x).val _ _ _ _ = _
        have hh := E_w P true (opp h x).val x
        change evalStep P (localP P true x) (opp h x).val (w P) x = _ at hh
        rw [evalStep,if_pos hx] at hh
        exact hh
    · unfold run
      exact expected_outside _ _ _ _ _ _ hx _

/-- The worst survival recursion bounds *every* finite conditional survival
probability under the local policy, and every initial history. -/
theorem run_survival (P : Param) (s : Bool) (opp : Policy) (n : ℕ)
    (h : History) (x : ℝ) : run P s opp n h x (active P)≤S P s n x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : Interior P x
    · have hp := ih ((true,true)::h) (x+1)
      have hq := ih ((true,false)::h) (x-P.d)
      have hf := ih ((false,true)::h) (x-P.a)
      have hg := ih ((false,false)::h) (x+1)
      unfold run at hp hq hf hg ⊢
      rw [expected,if_pos hx]
      have h1 := mix_mono ((policies P s opp).1 h x).property.1
        ((policies P s opp).1 h x).property.2 ((policies P s opp).2 h x).property.1
        ((policies P s opp).2 h x).property.2 hp hq hf hg
      refine h1.trans ?_
      have hK := E_le_K P s (opp h x).val (opp h x).property (S P s n) x
      cases s
      · change evalStep P (opp h x).val (localP P false x) (S P false n) x≤_ at hK
        rw [evalStep,if_pos hx] at hK
        exact hK
      · change evalStep P (localP P true x) (opp h x).val (S P true n) x≤_ at hK
        rw [evalStep,if_pos hx] at hK
        exact hK
    · unfold run
      rw [expected_outside _ _ _ _ _ _ hx,active,if_neg hx]
      exact S_nonneg _ _ _ _

/-- Actual conditional survival tail under either local policy. -/
theorem history_geometric (P : Param) :
    ∃ m : ℕ, 0<m ∧ ∀ s opp n h x,
      run P s opp n h x (active P) ≤ tailBound m n := by
  obtain ⟨m,hm,hS⟩ := geometric_survival P
  refine ⟨m,hm,?_⟩
  intro s opp n h x
  refine ((run_survival P s opp n h x).trans (hS s n x)).trans ?_
  unfold tailBound
  simpa using (mul_le_mul_of_nonneg_left (active_le_one P x)
    (show 0≤(1/2:ℝ)^(n/m) by positivity))

theorem run_survival_tendsto_zero (P : Param) (s : Bool) (opp : Policy)
    (h : History) (x : ℝ) :
    Tendsto (fun n => run P s opp n h x (active P)) atTop (𝓝 0) := by
  obtain ⟨m,hm,H⟩ := history_geometric P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tailBound_tendsto hm) ?_ (fun n => H s opp n h x)
  intro n
  unfold run
  have hh := expected_mono P (policies P s opp).1 (policies P s opp).2 n
    (fun _=>0) (active P) (active_nonneg P) h x
  rwa [expected_const] at hh

end
end MS
