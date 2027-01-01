module
public import LateRace
public import Frontier
@[expose] public section
namespace DH

/-- Two-terminal race obtained from a pair of clear vertical paths and
one bridge; all times and durations use the same normalized scale. -/
structure TerminalRace (lam : ℝ) (u v w : ℝ) (oldMain oldSide : Bool)
    (a b : ℝ) (newMain newSide : Bool) : Prop where
  main_le : a≤u
  side_le : b≤v
  main_bridge : a≤b+w/rate lam newSide
  side_bridge : b≤a+w/rate lam newMain
  main_origin : (a=u ∧ newMain=oldMain) ∨ (a=b+w/rate lam newSide ∧ newMain=newSide)
  side_origin : (b=v ∧ newSide=oldSide) ∨ (b=a+w/rate lam newMain ∧ newSide=newMain)

theorem race_cases {lam u v w a b : ℝ} (hlam : 1≤lam) (hw : 0<w)
    {c d c' d' : Bool} (h : TerminalRace lam u v w c d a b c' d') :
    (a=u ∧ b=v ∧ c'=c ∧ d'=d) ∨
    (a=u ∧ b=u+w/rate lam c ∧ c'=c ∧ d'=c) ∨
    (b=v ∧ a=v+w/rate lam d ∧ c'=d ∧ d'=d) := by
  rcases h.main_origin with ⟨ha,hc⟩|⟨ha,hc⟩ <;> rcases h.side_origin with ⟨hb,hd⟩|⟨hb,hd⟩
  · exact Or.inl ⟨ha,hb,hc,hd⟩
  · exact Or.inr (Or.inl ⟨ha,by simpa [ha,hc] using hb,hc,hd.trans hc⟩)
  · exact Or.inr (Or.inr ⟨hb,by simpa [hb,hd] using ha,hc.trans hd,hd⟩)
  · have hh₁ := div_pos hw (rate_pos hlam d')
    have hh₂ := div_pos hw (rate_pos hlam c')
    linarith

theorem race_same {lam u v w a b : ℝ} (hlam : 1≤lam) (hw : 0<w)
    {c c' d' : Bool} (h : TerminalRace lam u v w c c a b c' d') :
    c'=c ∧ d'=c := by
  rcases race_cases hlam hw h with hh|hh|hh <;> exact ⟨hh.2.2.1,hh.2.2.2⟩

theorem race_keep {lam u v w a b : ℝ} (hlam : 1≤lam) (hw : 0<w)
    {c d c' d' : Bool} (h : TerminalRace lam u v w c d a b c' d')
    (h₁ : v<u+w/rate lam c) (h₂ : u<v+w/rate lam d) :
    c'=c ∧ d'=d := by
  rcases race_cases hlam hw h with hh|hh|hh
  · exact ⟨hh.2.2.1,hh.2.2.2⟩
  · exact False.elim (not_lt_of_ge (hh.2.1 ▸ h.side_le) h₁)
  · exact False.elim (not_lt_of_ge (hh.2.1 ▸ h.main_le) h₂)

theorem race_main_cross {lam u v w a b : ℝ} (hlam : 1≤lam) (hw : 0<w)
    {c d c' d' : Bool} (h : TerminalRace lam u v w c d a b c' d')
    (h₁ : u+w/rate lam c<v) : c'=c ∧ d'=c := by
  rcases race_cases hlam hw h with hh|hh|hh
  · obtain ⟨ha,hb,hc,hd⟩ := hh
    have hh := h.side_bridge
    rw [hb,ha,hc] at hh
    linarith
  · exact ⟨hh.2.2.1,hh.2.2.2⟩
  · obtain ⟨hb,ha,hc,hd⟩ := hh
    have hh := h.main_le
    rw [ha] at hh
    linarith [div_pos hw (rate_pos hlam c),div_pos hw (rate_pos hlam d)]

theorem race_side_cross {lam u v w a b : ℝ} (hlam : 1≤lam) (hw : 0<w)
    {c d c' d' : Bool} (h : TerminalRace lam u v w c d a b c' d')
    (h₁ : v+w/rate lam d<u) : c'=d ∧ d'=d := by
  rcases race_cases hlam hw h with hh|hh|hh
  · obtain ⟨ha,hb,hc,hd⟩ := hh
    have hh := h.main_bridge
    rw [hb,ha,hd] at hh
    linarith
  · obtain ⟨ha,hb,hc,hd⟩ := hh
    have hh := h.side_le
    rw [hb] at hh
    linarith [div_pos hw (rate_pos hlam c),div_pos hw (rate_pos hlam d)]
  · exact ⟨hh.2.2.1,hh.2.2.2⟩

theorem race_main_first {lam u v w a b : ℝ} (hlam : 1≤lam) (hw : 0<w)
    {c d c' d' : Bool} (h : TerminalRace lam u v w c d a b c' d') (h₁ : u<v) : c'=c := by
  rcases race_cases hlam hw h with hh|hh|hh
  · exact hh.2.2.1
  · exact hh.2.2.1
  · obtain ⟨hb,ha,hc,hd⟩ := hh
    have hh := h.main_le
    rw [ha] at hh
    linarith [div_pos hw (rate_pos hlam d)]

/-- Concrete scalar data for every tested stage, with explicitly proved
earlier arrival and exact edge race rules. -/
structure TestRaces (F : Colors) (B : ℕ→Band) (lam : ℝ) (N : ℕ) where
  lam_ge : 1≤lam
  δ : ℕ→ℝ
  δ_pos : ∀ r,0<δ r
  δ_small : ∀ η>0,∃ M,∀ r, M≤3*r+1 → δ r<η
  gap : ∀ r, 1<(B (testSide r)).α → 10*(δ r)^2<(B (testSide r)).α-1
  u : ℕ→ℝ
  v : ℕ→ℝ
  w : ℕ→ℝ
  a : ℕ→ℝ
  b : ℕ→ℝ
  w_pos : ∀ r,0<w r
  approx : ∀ r,N≤3*r+1 → Approx lam (B (testSide r)) (δ r)
    (F (3*r+1) 0) (F (3*r+1) (testSide r)) (u r) (v r) (w r)
  race : ∀ r,N≤3*r+1 → TerminalRace lam (u r) (v r) (w r)
    (F (3*r+1) 0) (F (3*r+1) (testSide r)) (a r) (b r)
    (F (3*r+2) 0) (F (3*r+2) (testSide r))

variable {F : Colors} {B : ℕ→Band} {lam : ℝ} {N : ℕ}
theorem TestRaces.keep (T : TestRaces F B lam N) {i : ℕ} (h : (B i).mem lam) :
    ∃ M≥N,KeepTarget F i M := by
  obtain ⟨η,hη,hkeep⟩ := late_forward_keep T.lam_ge (B i) h
  obtain ⟨J,hJ⟩ := T.δ_small η hη
  refine ⟨max N J,le_max_left _ _,?_⟩
  intro r hr hi hm hs
  have hn := (le_max_left N J).trans hr
  have hdelta := hJ r ((le_max_right N J).trans hr)
  have hv := T.approx r hn
  have hrace := T.race r hn
  rw [hi,hm,hs] at hv hrace
  obtain ⟨h₁,h₂⟩ := hkeep _ _ _ _ (T.δ_pos r) hdelta hv
  apply race_keep T.lam_ge (T.w_pos r) hrace
  · simpa [rate] using h₁
  · exact h₂

theorem TestRaces.kill (T : TestRaces F B lam N)
    (hout : ∀ i>0,¬(B i).mem lam) : LateKill F := by
  intro i hi
  obtain ⟨η,hη,hlose⟩ := late_forward_lose T.lam_ge (B i) (hout i hi)
  obtain ⟨η',hη',hrev⟩ := late_reverse_lose T.lam_ge (B i) (hout i hi)
  obtain ⟨M,hM⟩ := T.δ_small (min η η') (lt_min hη hη')
  refine ⟨max M N,?_⟩
  intro r hr he hmain
  have hn := (le_max_right M N).trans hr
  have hd := hM r ((le_max_left M N).trans hr)
  have hx := T.approx r hn
  have hx' := T.race r hn
  rw [he] at hx hx'
  cases hm:F (3*r+1) 0 <;> cases hs:F (3*r+1) i <;> rw [hm,hs] at hx hx'
  · obtain ⟨h₁,h₂⟩ := race_same T.lam_ge (T.w_pos r) hx'
    rw [h₁,h₂]
  · have hh := hlose _ _ _ _ (T.δ_pos r) (hd.trans_le (min_le_left _ _)) hx
    rcases hh with h|h
    · obtain ⟨h₁,h₂⟩ := race_main_cross T.lam_ge (T.w_pos r) hx' (by simpa [rate] using h)
      rw [h₁,h₂]
    · obtain ⟨h₁,h₂⟩ := race_side_cross T.lam_ge (T.w_pos r) hx' h
      rw [h₁,hm] at hmain
      contradiction
  · have hh := hrev _ _ _ _ (T.δ_pos r) (hd.trans_le (min_le_right _ _)) hx
    obtain ⟨h₁,h₂⟩ := race_main_cross T.lam_ge (T.w_pos r) hx' hh
    rw [h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := race_same T.lam_ge (T.w_pos r) hx'
    rw [h₁,h₂]

theorem TestRaces.permanent (T : TestRaces F B lam N) (hout : ∀ i>0,¬(B i).mem lam) :
    ∃ M≥N,∀ r, M≤3*r+1 → F (3*r+1) 0=true → F (3*r+2) 0=true := by
  rcases lt_or_eq_of_le T.lam_ge with hlam|hlam
  · obtain ⟨η,hη,hf⟩ := fast_main_uniform hlam
    obtain ⟨M,hM⟩ := T.δ_small η hη
    refine ⟨max N M,le_max_left _ _,?_⟩
    intro r hr hmain
    have hn := (le_max_left N M).trans hr
    have hdelta := hM r ((le_max_right N M).trans hr)
    have hv := T.approx r hn
    have hR := T.race r hn
    cases hs:F (3*r+1) (testSide r) <;> rw [hmain,hs] at hv hR
    · exact race_main_first T.lam_ge (T.w_pos r) hR (hf _ _ _ _ _ (T.δ_pos r) hdelta hv)
    · exact (race_same T.lam_ge (T.w_pos r) hR).1
  · subst lam
    refine ⟨N,le_rfl,?_⟩
    intro r hn hmain
    have hg : 1<(B (testSide r)).α := by
      apply alpha_strict_of_not_mem_one
      exact hout _ (testSide_pos _)
    have hv := T.approx r hn
    have hR := T.race r hn
    cases hs:F (3*r+1) (testSide r) <;> rw [hmain,hs] at hv hR
    ·
      exact race_main_first T.lam_ge (T.w_pos r) hR (fast_main_one (T.gap r hg) hv)
    · exact (race_same T.lam_ge (T.w_pos r) hR).1

#print axioms DH.race_cases
#print axioms DH.TestRaces.keep
#print axioms DH.TestRaces.kill
#print axioms DH.TestRaces.permanent
end DH
