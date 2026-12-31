import Gap

namespace MS
open Set
noncomputable section

instance (P : Param) (x : ℝ) : Decidable (Interior P x) := by
  unfold Interior
  infer_instance

/-- Absorbed states are retained. The weights of the four possible next
states are exactly the independent product of the two current mixtures. -/
def evalStep (P : Param) (p q : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  if Interior P x then mix p q (A f x) (B P f x) (F P f x) (A f x) else f x

theorem evalStep_mono {P : Param} {p q : ℝ} (hp : p∈Prob) (hq : q∈Prob)
    {f g : ℝ→ℝ} (hfg : ∀ x, f x≤g x) (x : ℝ) :
    evalStep P p q f x≤evalStep P p q g x := by
  unfold evalStep
  split_ifs
  · exact mix_mono hp.1 hp.2 hq.1 hq.2 (hfg _) (hfg _) (hfg _) (hfg _)
  · exact hfg x

theorem evalStep_const (P : Param) (p q c x : ℝ) :
    evalStep P p q (fun _=>c) x=c := by unfold evalStep A B F; split_ifs <;> simp

theorem evalStep_sub (P : Param) (p q : ℝ) (f g : ℝ→ℝ) (x : ℝ) :
    evalStep P p q (fun y=>f y-g y) x=evalStep P p q f x-evalStep P p q g x := by
  unfold evalStep A B F
  split_ifs <;> simp [mix_sub]

theorem evalStep_smul (P : Param) (p q c : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    evalStep P p q (fun y=>c*f y) x=c*evalStep P p q f x := by
  unfold evalStep A B F
  split_ifs
  · unfold mix avg; ring
  · rfl

/-- s=true: row player uses its local policy; s=false: column player does. -/
def localP (P : Param) (s : Bool) (x : ℝ) : ℝ :=
  if s then rowP (A (w P) x) (B P (w P) x) (F P (w P) x)
  else colP (A (w P) x) (B P (w P) x) (F P (w P) x)

theorem local_mem (P : Param) (s : Bool) (x : ℝ) : localP P s x∈Prob := by
  cases s
  · exact col_mem (B_le_A (P:=P) (w_profile P).mono x) (F_le_A (P:=P) (w_profile P).mono x)
  · exact row_mem (B_le_A (P:=P) (w_profile P).mono x) (F_le_A (P:=P) (w_profile P).mono x)

def E (P : Param) (s : Bool) (r : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  if s then evalStep P (localP P s x) r f x
  else evalStep P r (localP P s x) f x

/-- Maximization over the arbitrary opposing player's pure actions gives an
upper envelope for all opposing mixed actions and all histories. -/
def K (P : Param) (s : Bool) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  max (E P s 0 f x) (E P s 1 f x)

theorem E_mono {P : Param} {s : Bool} {r : ℝ} (hr : r∈Prob)
    {f g : ℝ→ℝ} (hfg : ∀ x, f x≤g x) (x : ℝ) :
    E P s r f x≤E P s r g x := by
  cases s
  · exact evalStep_mono (P:=P) hr (local_mem P false x) hfg x
  · exact evalStep_mono (P:=P) (local_mem P true x) hr hfg x

theorem E_const (P : Param) (s : Bool) (r c x : ℝ) :
    E P s r (fun _=>c) x=c := by cases s <;> simp [E, evalStep_const]

theorem E_sub (P : Param) (s : Bool) (r : ℝ) (f g : ℝ→ℝ) (x : ℝ) :
    E P s r (fun y=>f y-g y) x=E P s r f x-E P s r g x := by
  cases s <;> simp [E,evalStep_sub]

theorem E_smul (P : Param) (s : Bool) (r c : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    E P s r (fun y=>c*f y) x=c*E P s r f x := by
  cases s <;> simp [E,evalStep_smul]

theorem E_outside (P : Param) (s : Bool) (r : ℝ) (f : ℝ→ℝ) (x : ℝ)
    (hx : ¬ Interior P x) : E P s r f x=f x := by cases s <;> simp [E,evalStep,hx]

theorem E_affine (P : Param) (s : Bool) (r : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    E P s r f x=avg r (E P s 1 f x) (E P s 0 f x) := by
  by_cases hx : Interior P x
  · cases s <;> simp [E,evalStep,hx,mix,avg] <;> ring
  · simp [E_outside _ _ _ _ _ hx]

theorem E_le_K (P : Param) (s : Bool) (r : ℝ) (hr : r∈Prob) (f : ℝ→ℝ) (x : ℝ) :
    E P s r f x≤K P s f x := by
  rw [E_affine]
  exact (avg_mono hr.1 hr.2 (le_max_right _ _) (le_max_left _ _)).trans_eq (avg_same _ _)

theorem K_mono {P : Param} {s : Bool} {f g : ℝ→ℝ} (hfg : ∀ x, f x≤g x) (x : ℝ) :
    K P s f x≤K P s g x := by
  exact max_le_max (E_mono (by constructor <;> norm_num) hfg x)
    (E_mono (by constructor <;> norm_num) hfg x)

theorem K_const (P : Param) (s : Bool) (c x : ℝ) : K P s (fun _=>c) x=c := by
  simp [K,E_const]

theorem K_smul (P : Param) (s : Bool) {c : ℝ} (hc : 0≤c) (f : ℝ→ℝ) (x : ℝ) :
    K P s (fun y=>c*f y) x=c*K P s f x := by
  unfold K
  rw [E_smul,E_smul]
  exact (mul_max_of_nonneg _ _ hc).symm

def active (P : Param) (x : ℝ) : ℝ := if Interior P x then 1 else 0
theorem active_nonneg (P : Param) (x : ℝ) : 0≤active P x := by unfold active; split_ifs <;> norm_num
theorem active_le_one (P : Param) (x : ℝ) : active P x≤1 := by unfold active; split_ifs <;> norm_num

theorem K_active_le (P : Param) (s : Bool) (x : ℝ) : K P s (active P) x≤active P x := by
  by_cases hx : Interior P x
  · rw [active,if_pos hx,← K_const P s 1 x]
    exact K_mono (active_le_one P) x
  · simp [K,E_outside _ _ _ _ _ hx,active,hx]

/-- With its own optimal local policy, the corresponding value coordinate
is exactly preserved in conditional expectation, even against a pure
or mixed arbitrary current action. -/
def Z (P : Param) (s : Bool) (x : ℝ) : ℝ := if s then w P x else 1-w P x
def U (P : Param) (s : Bool) (x : ℝ) : ℝ := 1-(Z P s x)^2

theorem Z_bounds (P : Param) (s : Bool) (x : ℝ) : 0≤Z P s x ∧ Z P s x≤1 := by
  have hn := (w_profile P).nonneg x
  have h1 := (w_profile P).le_one x
  cases s <;> simp [Z] <;> constructor <;> linarith

theorem U_bounds (P : Param) (s : Bool) (x : ℝ) : 0≤U P s x ∧ U P s x≤1 := by
  have h := Z_bounds P s x
  have h2 := mul_le_mul h.2 h.2 h.1 (by norm_num : (0:ℝ)≤1)
  unfold U
  constructor <;> nlinarith [sq_nonneg (Z P s x)]

theorem E_w (P : Param) (s : Bool) (r x : ℝ) : E P s r (w P) x=w P x := by
  by_cases hx : Interior P x
  · have hb := B_le_A (P:=P) (w_profile P).mono x
    have hf := F_le_A (P:=P) (w_profile P).mono x
    cases s
    · change evalStep P r (localP P false x) (w P) x=_
      rw [evalStep,if_pos hx]
      change mix r (colP (A (w P) x) (B P (w P) x) (F P (w P) x)) _ _ _ _ = _
      rw [col_value hb hf,← T_inside _ _ hx,T_fixed]
    · change evalStep P (localP P true x) r (w P) x=_
      rw [evalStep,if_pos hx]
      change mix (rowP (A (w P) x) (B P (w P) x) (F P (w P) x)) r _ _ _ _ = _
      rw [row_value hb hf,← T_inside _ _ hx,T_fixed]
  · exact E_outside _ _ _ _ _ hx

theorem E_Z (P : Param) (s : Bool) (r x : ℝ) : E P s r (Z P s) x=Z P s x := by
  cases s
  · change E P false r (fun y=>1-w P y) x=1-w P x
    rw [E_sub P false r (fun _=>1) (w P),E_const,E_w]
  · exact E_w _ _ _ _

theorem E_square (P : Param) (s : Bool) (r : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    E P s r (fun y=>(f y)^2) x =
      2*f x*E P s r f x - (f x)^2 + E P s r (fun y=>(f y-f x)^2) x := by
  by_cases hx : Interior P x
  · cases s <;> simp [E,evalStep,hx,A,B,F,mix,avg] <;> ring
  · simp only [E_outside _ _ _ _ _ hx]
    ring

abbrev GapWitness (P : Param) (γ : ℝ) :=
  ∀ x, Interior P x →
    γ≤|A (w P) x-w P x| ∧ γ≤|B P (w P) x-w P x| ∧ γ≤|F P (w P) x-w P x|

theorem gap_squares {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) {x : ℝ} (hx : Interior P x) :
    γ^2≤(Z P s (x+1)-Z P s x)^2 ∧
    γ^2≤(Z P s (x-P.d)-Z P s x)^2 ∧
    γ^2≤(Z P s (x-P.a)-Z P s x)^2 := by
  obtain ⟨ha,hb,hf⟩ := hgap x hx
  have sq : ∀ t : ℝ, γ≤|t| → γ^2≤t^2 := by
    intro t ht
    rw [← sq_abs t]
    exact pow_le_pow_left₀ hγ.le ht 2
  have h1 := sq _ ha
  have h2 := sq _ hb
  have h3 := sq _ hf
  unfold A at h1
  unfold B at h2
  unfold F at h3
  cases s <;> simp [Z] <;> constructor
  · nlinarith
  · constructor <;> nlinarith
  · exact h1
  · exact ⟨h2,h3⟩

/-- The uniform square drift, expressed in terms of actual independent
two-action mixture expectation; at terminal states it is zero. -/
theorem E_drift {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (r : ℝ) (hr : r∈Prob) (x : ℝ) :
    E P s r (U P s) x≤U P s x-γ^2*active P x := by
  by_cases hx : Interior P x
  · have hsq := E_square P s r (Z P s) x
    rw [E_Z] at hsq
    obtain ⟨hA,hB,hF⟩ := gap_squares hγ hgap s hx
    have hb : γ^2≤E P s r (fun y=>(Z P s y-Z P s x)^2) x := by
      have hp := local_mem P s x
      cases s
      · change γ^2≤evalStep P r (localP P false x) (fun y=>(Z P false y-Z P false x)^2) x
        rw [evalStep,if_pos hx]
        simpa only [mix_same,A,B,F] using mix_mono hr.1 hr.2 hp.1 hp.2 hA hB hF hA
      · change γ^2≤evalStep P (localP P true x) r (fun y=>(Z P true y-Z P true x)^2) x
        rw [evalStep,if_pos hx]
        simpa only [mix_same,A,B,F] using mix_mono hp.1 hp.2 hr.1 hr.2 hA hB hF hA
    change E P s r (fun y=>1-(Z P s y)^2) x≤1-(Z P s x)^2-γ^2*active P x
    rw [E_sub P s r (fun _=>1) (fun y=>(Z P s y)^2),E_const,active,if_pos hx]
    nlinarith
  · rw [E_outside _ _ _ _ _ hx,active,if_neg hx,mul_zero,sub_zero]

theorem K_drift {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (x : ℝ) : K P s (U P s) x≤U P s x-γ^2*active P x :=
  max_le (E_drift hγ hgap s 0 (by constructor <;> norm_num) x)
    (E_drift hγ hgap s 1 (by constructor <;> norm_num) x)

end
end MS
