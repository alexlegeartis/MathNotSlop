module
public import Extinction
public import Scale
@[expose] public section
open Set Finset
namespace DH

theorem delta_small {B m} (hm : ScaleConditions B m) :
    ∀ η>0,∃ M : ℕ,∀ r, M≤3*r+1 → 1/m (3*r+1)<η := by
  intro η hη
  obtain ⟨M,hM⟩ := exists_nat_gt (1/η)
  refine ⟨M,?_⟩
  intro r hr
  have hh : (M:ℝ)≤((3*r+1:ℕ):ℝ) := by exact_mod_cast hr
  have hpos : 0<m (3*r+1) := by linarith [scale_ge hm (3*r+1)]
  have hx : 1/η<m (3*r+1) := by linarith [hm.1 (3*r+1)]
  exact (div_lt_iff₀ hpos).mpr (by have := (div_lt_iff₀ hη).mp hx; nlinarith)

namespace Run
variable {B : ℕ→Band} {m : ℕ→ℝ} {lam : ℝ} (R : Run (lengths B m) lam)
theorem good_approx {N : ℕ} (hm : ScaleConditions B m) (hN : R.SeedBefore N)
    (r : ℕ) (hn : N≤3*r+1) (hg : R.Good (3*r+1)) :
    let T:=R.terminal_model (lengths_ge hm) hN
    Approx lam (B (testSide r)) (1/m (3*r+1))
      (T.colors (3*r+1) 0) (T.colors (3*r+1) (testSide r))
      (T.direct (3*r+1) 0 (Nat.zero_le _)/(m (3*r+1))^8)
      (T.direct (3*r+1) (testSide r) (testSide_le r)/(m (3*r+1))^8)
      (T.raw (.bridge r)/(m (3*r+1))^8) := by
  dsimp only
  let T:=R.terminal_model (lengths_ge hm) hN
  let n:=3*r+1
  let x:=m n
  have hx : 4≤x := scale_ge hm n
  have hnew (i : ℕ) (hi : i≤active (n+1)) (hOld : i≤active n):
      |T.direct n i hi/x^8-(if i=0 then 1 else (B i).α)/rate lam (T.colors n i)|≤2*(1/x)^2 := by
    let s : Segment:=.vertical n i hi
    have hs : s.start=term n i hOld := by simp [s,Segment.start,parentIndex,hOld]
    have hz : R.time (.inl s.start)≤x^4 := R.good_old hm hN hn hg _ (by simp [s,Segment.start,term,Vertex.level,n])
    have hh := R.good_raw hm hg (s:=s) rfl
    change |R.raw s-(if i=0 then 1 else (B i).α)*x^8|≤x^6+1 at hh
    have h := direct_error R.rate_ge (R.color (.inl s.start)) hx (R.nonneg _) hz hh
    rw [T.colors_valid _ _ hOld]
    rw [←hs]
    exact h
  have h₀ := hnew 0 (Nat.zero_le _) (Nat.zero_le _)
  have h₁ := hnew (testSide r) (testSide_le r) (test_exists_old r)
  constructor
  · simpa using h₀
  · simpa [ne_of_gt (testSide_pos r)] using h₁
  · exact bridge_error hx (R.good_raw hm hg (s:=.bridge r) rfl)

noncomputable def good_tests {N : ℕ} (hm : ScaleConditions B m) (hN : R.SeedBefore N)
    (hLam : lam≤(N:ℝ)+4) (hg : ∀ n≥N,R.Good n) :
    TestRaces (R.terminal_model (lengths_ge hm) hN).colors B lam N :=
  (R.terminal_model (lengths_ge hm) hN).tests B (fun n=>(m n)^4)
    (fun r=>(m (3*r+1))^8) (fun r=>1/m (3*r+1))
    (fun n hn=>R.good_time hm hN hn (hLam.trans (add_le_add_left (show (N:ℝ)≤n by exact_mod_cast hn) 4)) (hg n hn))
    (fun r=>by have := scale_ge hm (3*r+1); positivity)
    (fun r=>by have := scale_ge hm (3*r+1); positivity)
    (delta_small hm) hm.2.1 (fun r hr=>R.good_approx hm hN r hr (hg _ hr))

theorem excluded {N : ℕ} (hm : ScaleConditions B m) (hN : R.SeedBefore N)
    (hLam : lam≤(N:ℝ)+4) (hg : ∀ n≥N,R.Good n)
    (hout : ∀ i>0,¬(B i).mem lam) : ¬R.BothInfinite := by
  let T:=R.terminal_model (lengths_ge hm) hN
  have hRules := T.actual_rules (fun n=>(m n)^4)
    (fun n hn=>R.good_time hm hN hn (hLam.trans (add_le_add_left (show (N:ℝ)≤n by exact_mod_cast hn) 4)) (hg n hn))
  obtain ⟨M,hM,he⟩ := T.global_untargeted hRules (R.good_tests hm hN hLam hg) hout
  exact R.terminal_mono_extinction (lengths_ge hm) hN hM (he M le_rfl)

def SeedPattern (N i : ℕ) : Prop :=
  ∀ t : Terminal,t.val.1=N→R.seed (.inl t)=some (t.val.2==i)

theorem included {N i : ℕ} (hm : ScaleConditions B m) (hN : R.SeedBefore N)
    (hi : 0<i) (hia : i≤active N) (hLam : lam≤(N:ℝ)+4) (hg : ∀ n≥N,R.Good n)
    (hSeed : R.SeedPattern N i)
    (η : ℝ) (hsmall : ∀ r,N≤3*r+1 → 1/m (3*r+1)<η)
    (hkeep : ∀ δ u v w : ℝ, 0<δ → δ<η → Approx lam (B i) δ false true u v w →
        v<u+w ∧ u<v+w/lam) : R.BothInfinite := by
  let T:=R.terminal_model (lengths_ge hm) hN
  have hRules := T.actual_rules (fun n=>(m n)^4)
    (fun n hn=>R.good_time hm hN hn (hLam.trans (add_le_add_left (show (N:ℝ)≤n by exact_mod_cast hn) 4)) (hg n hn))
  have hp : Pattern T.colors N i := by
    intro j hj
    rw [T.colors_valid _ _ hj]
    exact (R.seed_time _ _ (hSeed (term N j hj) rfl)).2
  let hraces := R.good_tests hm hN hLam hg
  have hk : KeepTarget T.colors i N := by
    intro r hr he hmain hside
    have ha := hraces.approx r hr
    have hRace := hraces.race r hr
    rw [he,hmain,hside] at ha hRace
    obtain ⟨h₁,h₂⟩ := hkeep _ _ _ _ (hraces.δ_pos r) (hsmall r hr) ha
    exact race_keep R.rate_ge (hraces.w_pos r) hRace (by simpa [rate] using h₁) h₂
  exact R.terminal_infinite (lengths_ge hm) hN hi hia (pattern_forever hRules hi hia hp hk)

end Run
#print axioms DH.Run.excluded
#print axioms DH.Run.included
end DH
