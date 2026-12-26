import ABT.Law
import ABT.Improvement

/-! The distance (1.6), with its consecutive terms grouped two at a time. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

abbrev Sticks := ℕ → ℝ × ℝ

/-- GEM(1) in consecutive pairs. The same random sequence is used for all sizes. -/
def gem (w : Ω) : Sticks
  | 0 => (1 - ((w 0).1 : ℝ), ((w 0).1 : ℝ) * (1 - ((w 0).2 : ℝ)))
  | i+1 => (((w 0).1 : ℝ) * ((w 0).2 : ℝ)) • gem (tl w) i

lemma meas_gem : Measurable gem := by
  apply measurable_pi_lambda
  intro i
  induction i with
  | zero => simp only [gem]; fun_prop
  | succ i ih =>
    simp only [gem]
    exact Measurable.smul (by fun_prop) (ih.comp meas_tl)

def twoTerms (a : ℕ × ℕ) (c : ℝ) (x : ℝ × ℝ) : ℝ :=
  |c*x.1 - a.1| + |c*x.2 - a.2|

def l1 (n : ℕ) (a : Cycles) (x : Sticks) := ∑' i, twoTerms (a i) n (x i)

/-- Both natural and modified integer paths are coupled to the very same GEM sample. -/
def coupling (b : Bool) (n : ℕ) (w : Ω) := (cycles b n 0 w, gem w)
lemma measurable_coupling (b : Bool) (n : ℕ) : Measurable (coupling b n) :=
  (meas_cycles b n 0).prodMk meas_gem
lemma continuous_marginal (b : Bool) (n : ℕ) : Prod.snd ∘ coupling b n = gem := rfl

lemma block_resid (m : ℕ) (e : ℝ) (p : Box) :
    (last m p : ℝ) + finish m e p = (m+e) * ((p.1 : ℝ) * (p.2 : ℝ)) := by
  rw [last, finish, resid, k₀, resid, mul_assoc]

lemma two_eq (b : Bool) (m : ℕ) (e : ℝ) (w : Ω) (i : ℕ) :
    twoTerms (cycles b m e w i) (m+e) (gem w i) = term (some b) m e w i := by
  induction i generalizing m e w with
  | zero =>
    obtain ⟨h₁,h₂⟩ := mid_bounds b m e (w 0)
    simp only [twoTerms,cycles,drops,gem,term,charge,cost,via,Nat.cast_sub h₁,Nat.cast_sub h₂]
    have a : (k₀ m (w 0) : ℝ) + err m e (w 0).1 = (m+e) * ((w 0).1 : ℝ) := resid ..
    have c := block_resid m e (w 0)
    congr 2
    · linarith
    · linarith
  | succ i ih =>
    rw [cycles,gem,term,← ih,block_resid]
    simp only [twoTerms, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc]

lemma l1_eq (b : Bool) (n : ℕ) (w : Ω) :
    l1 n (cycles b n 0 w) (gem w) = total (some b) n 0 w := by
  unfold l1 total
  apply tsum_congr
  intro i
  simpa using two_eq b n 0 w i

theorem distance_bounded (b : Bool) (n : ℕ) (w : Ω) :
    l1 n (cycles b n 0 w) (gem w) ≤ 2*(n:ℝ) := by
  rw [l1_eq]
  simpa [budget] using total_bound (some b) n (e := 0) le_rfl w

theorem integrable_distance (b : Bool) (n : ℕ) :
    Integrable (fun w ↦ l1 n (cycles b n 0 w) (gem w)) := by
  simp_rw [l1_eq]
  exact int_total _ _ le_rfl

def distance (a : ℕ → Ω → Cycles) (n : ℕ) : ℝ := ∫ w, l1 n (a n w) (gem w)
def scheme (b : Bool) (n : ℕ) := cycles b n 0
lemma distance_eq (b : Bool) (n : ℕ) : distance (scheme b) n = D b n 0 := by
  simp [distance,scheme,l1_eq,D,value]

end ABT
