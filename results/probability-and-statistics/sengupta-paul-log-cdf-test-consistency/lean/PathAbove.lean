import TestLaw
import WeightBase
import Witness
import ArrivalLimits
import Fractions
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section

def rank (r : ℝ) (n : ℕ) := ⌊r*(n:ℝ)⌋₊
def rf (r : ℝ) (n : ℕ) := (rank r n:ℝ)/n
lemma rf_lim {r : ℝ} (hr : 0 < r) : Tendsto (rf r) atTop (𝓝 r) := (Tent.rank_fraction hr).2
lemma rank_pos {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, 0 < rank r n :=
  (Tent.rank_fraction hr).1.eventually (eventually_gt_atTop 0)
lemma rank_lt {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∀ᶠ n in atTop, rank r n < rank s n := by
  have H := (rf_lim hr).eventually_lt (rf_lim (hr.trans hrs)) hrs
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn'
  have h := (div_lt_div_iff_of_pos_right (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega))).1 hn
  exact_mod_cast h
lemma rank_le {r : ℝ} (hr : 0 < r) (hs : r < 1) : ∀ᶠ n in atTop, rank r n ≤ n := by
  have H := (rf_lim hr).eventually (gt_mem_nhds hs)
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn'
  have h := (div_lt_one (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega))).1 hn
  exact_mod_cast h.le
lemma log_rf_lim {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => Real.log (rf r n)) atTop (𝓝 (Real.log r)) :=
  (Real.continuousAt_log hr.ne').tendsto.comp (rf_lim hr)

lemma path_above {P : Measure ℝ} {q : ℝ→ℝ}
    (hq : ∀ u ∈ Ioo (0:ℝ) 1, cdf P (q u) = u) (hqs : StrictMonoOn q (Ioo 0 1))
    {w : ℝ→ℝ} (hw : Continuous w)
    (hpos : ∀ u ∈ Ioo (0:ℝ) 1, 0 < w u)
    {a b c r1 r2 r3 : ℝ} (hab : a < b) (hbc : b < c)
    (hr1 : 0 < r1) (h1 : r1 < cdf P a) (h2 : cdf P b < r2)
    (hr3 : r2 < r3) (h3 : r3 < cdf P c)
    (hgap : 0 < (1-(b-a)/(c-a))*Real.log r1 + ((b-a)/(c-a))*Real.log r3 - Real.log r2) :
    ∃ d : ℝ, 0 < d ∧ ∀ ω : Ω, (∀ i, 0 < ω i) →
      Tendsto (fun n : ℕ => gamma ω n/n) atTop (𝓝 1) →
      ∀ᶠ n in atTop, d < D q (weightOf w) n ω := by
  have hr12 : r1 < r2 := lt_trans (h1.trans_le (monotone_cdf P hab.le)) h2
  have hr2 := hr1.trans hr12
  have hr3' := hr2.trans hr3
  have hr31 := h3.trans_le (cdf_le_one P c)
  have wp := hpos r2 ⟨hr2,hr3.trans hr31⟩
  let t := (b-a)/(c-a)
  let g := (1-t)*Real.log r1+t*Real.log r3-Real.log r2
  have gp : 0 < g := hgap
  refine ⟨w r2*g/4,by positivity,?_⟩
  intro ω hp hl
  have A1 := rank_uni (ω:=ω) hr1 hl
  have A2 := rank_uni (ω:=ω) hr2 hl
  have A3 := rank_uni (ω:=ω) hr3' hl
  have H1 := (log_rf_lim hr1).const_mul (1-t)
  have H3 := (log_rf_lim hr3').const_mul t
  have H := (H1.add H3).sub (log_rf_lim hr2)
  have J : Tendsto (fun n => w (rf r2 n)) atTop (𝓝 (w r2)) := hw.continuousAt.tendsto.comp (rf_lim hr2)
  filter_upwards [rank_pos hr1,rank_lt hr1 hr12,rank_lt hr2 hr3,rank_le hr3' hr31,
    A1.eventually (gt_mem_nhds h1), A2.eventually (lt_mem_nhds h2), A3.eventually (gt_mem_nhds h3),
    H.eventually (lt_mem_nhds (show g/2 < g by linarith)), J.eventually (lt_mem_nhds (show w r2/2 < w r2 by linarith)),
    eventually_ge_atTop 1] with n hri hrij hrjk hrk hu1 hu2 hu3 hg hwj hn
  let i := rank r1 n
  let j := rank r2 n
  let k := rank r3 n
  let x := fun l => q (uni ω n l)
  have hi : 0 < i := hri
  have hij : i < j := hrij
  have hjk : j < k := hrjk
  have hk : k ≤ n := hrk
  have ui (l : ℕ) (h0 : 0 < l) (hl : l ≤ n) : uni ω n l∈Ioo (0:ℝ) 1 :=
    ⟨uni_pos hp h0,uni_lt_one hp hl⟩
  have xi : x i < a := q_low hq (ui i hi (by omega)) hu1
  have xj : b < x j := q_high hq (ui j (by omega) (by omega)) hu2
  have xk : x k < c := q_low hq (ui k (by omega) hk) hu3
  have hm : ∀ l m, 0 < l → l < m → m ≤ n → x l < x m := fun l m h0 hlm hmn =>
    hqs (ui l h0 (by omega)) (ui m (by omega) hmn) (uni_mono hp n hlm)
  have ht : t ≤ frac x i j k := Tent.chord_mono hab hbc xi.le xj.le xk.le (hm j k (by omega) hjk hk)
  have hy : Real.log (rf r1 n) ≤ Real.log (rf r3 n) := by
    apply Real.log_le_log
    · exact div_pos (by exact_mod_cast hi) (by positivity)
    · apply (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).2
      exact_mod_cast (hij.trans hjk).le
  have HL : g/2 < chord x logRank i j k := by
    have H' : g/2 < (1-t)*Real.log (rf r1 n)+t*Real.log (rf r3 n)-Real.log (rf r2 n) := hg
    have E (r : ℝ) (hr : 0 < rank r n) : Real.log (rf r n) = logRank (rank r n)-Real.log n := by
      unfold rf logRank
      exact Real.log_div (by exact_mod_cast (show rank r n≠0 by omega)) (by positivity)
    rw [E r1 hi,E r2 (by omega),E r3 (by omega)] at H'
    rw [E r1 hi,E r3 (by omega)] at hy
    unfold chord
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hy)]
  change w r2*g/4 < test n x (weightOf w n)
  rw [test_strict x _ hm]
  apply lt_of_lt_of_le _ (le_stat hi hij hjk hk x logRank (weightOf w n))
  have J' : w r2/2 < weightOf w n j := hwj
  have P1 := mul_lt_mul_of_pos_left HL (show 0 < w r2/2 by positivity)
  have P2 := mul_le_mul_of_nonneg_right J'.le (show 0 ≤ chord x logRank i j k by linarith)
  nlinarith

end
end SP
