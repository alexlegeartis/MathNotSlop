module
public import Layer
@[expose] public section
open Set Finset
namespace DH
namespace TerminalModel
variable {lam : ℝ} {N : ℕ} (T : TerminalModel lam N)

theorem direct_bound {n : ℕ} (hn : N≤n) (i : ℕ) (hi : i≤active (n+1)) :
    T.time (term (n+1) i hi)≤T.direct n i hi :=
  (T.bounds (.vertical n i hi) hn).1

theorem untouched_actual {n i : ℕ} (hn : N≤n) (hi : i≤active (n+1))
    {D : ℝ} (hg : T.GoodTime (n+1) D) (ht : ¬tested n i) :
    T.colors (n+1) i=T.colors n (parentIndex n i) := by
  rw [T.colors_valid _ _ hi,T.colors_valid _ _ (parentIndex_le n i)]
  rcases T.isolated_origin hn hi hg with ⟨_,hc⟩|⟨r,hr,hc⟩
  · exact hc
  · exfalso
    apply ht
    have hh : n%3=1 ∧ n/3=r := by omega
    refine ⟨hh.1,?_⟩
    rw [hh.2]
    rcases hc with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1

theorem actual_test {r : ℕ} (hn : N≤3*r+1) {D : ℝ}
    (hg : T.GoodTime (3*r+2) D) :
    TerminalRace lam
      (T.direct (3*r+1) 0 (Nat.zero_le _))
      (T.direct (3*r+1) (testSide r) (testSide_le r))
      (T.raw (.bridge r))
      (T.colors (3*r+1) 0) (T.colors (3*r+1) (testSide r))
      (T.time (mainTerm (3*r+2))) (T.time (term (3*r+2) (testSide r) (testSide_le r)))
      (T.colors (3*r+2) 0) (T.colors (3*r+2) (testSide r)) := by
  rw [T.colors_valid _ _ (Nat.zero_le _),T.colors_valid _ _ (test_exists_old r),
    T.colors_valid _ _ (Nat.zero_le _),T.colors_valid _ _ (testSide_le r)]
  have hs₀ : (Segment.vertical (3*r+1) 0 (Nat.zero_le _)).start = mainTerm (3*r+1) := by
    simp [Segment.start,parentIndex,mainTerm,term]
  have hs₁ : (Segment.vertical (3*r+1) (testSide r) (testSide_le r)).start=
      term (3*r+1) (testSide r) (test_exists_old r) := by
    simp [Segment.start,parentIndex,test_exists_old r]
  have hb := T.bounds (.bridge r) hn
  refine ⟨T.direct_bound hn 0 _,T.direct_bound hn _ _,hb.2,hb.1,?_,?_⟩
  · rcases T.isolated_origin hn (i:=0) (Nat.zero_le _) hg with ⟨ht,hc⟩|⟨q,hq,hc⟩
    · exact Or.inl ⟨ht,by rwa [hs₀] at hc⟩
    · have he : q=r := by omega
      subst q
      rcases hc with h|h
      · exact Or.inr ⟨h.2.2,h.2.1⟩
      · have := testSide_pos r
        omega
  · rcases T.isolated_origin hn (i:=testSide r) (testSide_le r) hg with ⟨ht,hc⟩|⟨q,hq,hc⟩
    · exact Or.inl ⟨ht,by rwa [hs₁] at hc⟩
    · have he : q=r := by omega
      subst q
      rcases hc with h|h
      · have := testSide_pos r
        omega
      · exact Or.inr ⟨h.2.2,h.2.1⟩

theorem actual_rules (D : ℕ→ℝ) (hg : ∀ n≥N,T.GoodTime n (D n)) :
    Rules T.colors N := by
  constructor
  · intro n hn i hi ht
    exact T.untouched_actual hn hi (hg _ (by omega)) ht
  · intro r hr he
    have hR := T.actual_test hr (hg _ (by omega))
    rw [←he] at hR
    exact race_same T.lam_ge (T.raw_pos _) hR

end TerminalModel

theorem scale_race {lam u v w a b t : ℝ} {c d c' d' : Bool} (ht : 0<t)
    (R : TerminalRace lam u v w c d a b c' d') :
    TerminalRace lam (u/t) (v/t) (w/t) c d (a/t) (b/t) c' d' := by
  have divsum (x y r : ℝ) : (x+y/r)/t=x/t+(y/t)/r := by ring
  refine ⟨div_le_div_of_nonneg_right R.main_le ht.le,
    div_le_div_of_nonneg_right R.side_le ht.le,?_,?_,?_,?_⟩
  · rw [←divsum]
    exact div_le_div_of_nonneg_right R.main_bridge ht.le
  · rw [←divsum]
    exact div_le_div_of_nonneg_right R.side_bridge ht.le
  · rcases R.main_origin with ⟨he,hc⟩|⟨he,hc⟩
    · exact Or.inl ⟨congrArg (· / t) he,hc⟩
    · exact Or.inr ⟨by rw [he,divsum],hc⟩
  · rcases R.side_origin with ⟨he,hc⟩|⟨he,hc⟩
    · exact Or.inl ⟨congrArg (· / t) he,hc⟩
    · exact Or.inr ⟨by rw [he,divsum],hc⟩

namespace TerminalModel
variable {lam : ℝ} {N : ℕ} (T : TerminalModel lam N)

/-- Checkable deterministic conclusion for any sequence of genuinely
good layers and normalized direct/bridge errors. -/
noncomputable def tests (B : ℕ→Band) (D S δ : ℕ→ℝ)
    (hg : ∀ n≥N,T.GoodTime n (D n))
    (hS : ∀ r,0<S r)
    (hδ : ∀ r,0<δ r)
    (hsmall : ∀ η>0,∃ M,∀ r,M≤3*r+1 → δ r<η)
    (hgap : ∀ r,1<(B (testSide r)).α → 10*(δ r)^2<(B (testSide r)).α-1)
    (hApprox : ∀ r,N≤3*r+1 → Approx lam (B (testSide r)) (δ r)
        (T.colors (3*r+1) 0) (T.colors (3*r+1) (testSide r))
        (T.direct (3*r+1) 0 (Nat.zero_le _)/S r)
        (T.direct (3*r+1) (testSide r) (testSide_le r)/S r)
        (T.raw (.bridge r)/S r)) : TestRaces T.colors B lam N where
  lam_ge := T.lam_ge
  δ := δ
  δ_pos := hδ
  δ_small := hsmall
  gap := hgap
  u := fun r=>T.direct (3*r+1) 0 (Nat.zero_le _)/S r
  v := fun r=>T.direct (3*r+1) (testSide r) (testSide_le r)/S r
  w := fun r=>T.raw (.bridge r)/S r
  a := fun r=>T.time (mainTerm (3*r+2))/S r
  b := fun r=>T.time (term (3*r+2) (testSide r) (testSide_le r))/S r
  w_pos := fun r=>div_pos (T.raw_pos _) (hS r)
  approx := hApprox
  race := fun r hr=>scale_race (hS r) (T.actual_test hr (hg _ (by omega)))

theorem global_untargeted (hRules : Rules T.colors N) {B : ℕ→Band}
    (R : TestRaces T.colors B lam N) (hout : ∀ i>0,¬(B i).mem lam) :
    ∃ M≥N,∀ n≥M,∀ i≤active n,T.colors n i=T.colors n 0 := by
  obtain ⟨M,hM,hperm⟩ := R.permanent hout
  have hRules' : Rules T.colors M := ⟨fun n hn i hi ht=>hRules.untouched n (hM.trans hn) i hi ht,
    fun r hr he=>hRules.same r (hM.trans hr) he⟩
  have hp : ∀ n≥M,T.colors n 0=true → T.colors (n+1) 0=true := by
    intro n hn hm
    by_cases ht : tested n 0
    · obtain ⟨r,rfl,hr⟩ := test_repr ht
      exact hperm r hn hm
    · rw [hRules'.untouched n hn 0 (Nat.zero_le _) ht]
      simpa using hm
  obtain ⟨J,hJ,hmono⟩ := eventual_mono hRules' hp (R.kill hout)
  exact ⟨J,hM.trans hJ,hmono⟩

end TerminalModel
#print axioms DH.TerminalModel.actual_rules
#print axioms DH.TerminalModel.tests
#print axioms DH.TerminalModel.global_untargeted
end DH
