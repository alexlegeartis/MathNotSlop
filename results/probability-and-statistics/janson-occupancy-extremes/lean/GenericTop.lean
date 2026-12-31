import RecordLimit
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

/-- Full joint upper-order-statistic conditioning theorem for arbitrary
    regular triangular rows, not just finite support or a single maximum. -/
theorem pinned_generic_top (hLLT : LLTPrior) {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n) (hm : ∀ n,sumMass (P n) n (m n)≠0)
    (hc : Tendsto (centralOffset P m) atTop (𝓝 0))
    {den : ℝ} (hd : 0<den) (hdens : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 den))
    (j : ℕ) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop,TVClose (topLaw (P n) n j) (conditionedTop (P n) n (m n) j (hm n)) (ENNReal.ofReal ε) := by
  let d := min (ε/4) (1/4:ℝ)
  have hd0 : 0<d := lt_min (by positivity) (by norm_num)
  have hd1 : d≤1 := (min_le_right _ _).trans (by norm_num)
  have hdε : 4*d≤ε := by have H := min_le_left (ε/4) (1/4:ℝ); dsimp [d]; linarith
  let K := 4*(2:ℝ)^j/d
  have hK : 0<K := by dsimp [K]; positivity
  have HK : (2:ℝ)^j/(1+K/4)≤d := by
    apply (div_le_iff₀ (by positivity)).mpr
    have E : K*d=4*(2:ℝ)^j := by dsimp [K]; field_simp
    nlinarith
  have Hrec := recordTV_limit hLLT R hK m hdiv hm hc hd hdens d hd0 hd1
  have Hnum := (nar_lim hK).eventually (lt_mem_nhds (half_lt_self hK))
  filter_upwards [Hrec,Hnum] with n hn hrn
  have Hcount := count_low_bound (ae K n) (ae_lt_one hK n) (highRows P K hK n) n j
  change ((recRows P K hK n).prob {z|revealedCount z<j}).toReal≤_ at Hcount
  rw [ae_real hK] at Hcount
  have Hd : (2:ℝ)^j/(1+(n:ℝ)*ar K n/2)≤d :=
    (div_le_div_of_nonneg_left (by positivity : 0≤(2:ℝ)^j) (by positivity : 0<1+K/4) (by linarith)).trans HK
  have Hbad := Hcount.trans Hd
  have Hbad' : (recRows P K hK n).prob {z|revealedCount z<j}≤ENNReal.ofReal d := by
    apply (ENNReal.toReal_le_toReal (prob_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hd0.le]
    exact Hbad
  have H := top_from_record (splitRows P K hK n) n (m n) j (hm n) (ENNReal.ofReal d) hn
  apply tv_mono H
  have E : (ENNReal.ofReal d+ENNReal.ofReal d)+ENNReal.ofReal d+ENNReal.ofReal d=ENNReal.ofReal (4*d) := by
    rw [← ENNReal.ofReal_add hd0.le hd0.le,← ENNReal.ofReal_add (add_nonneg hd0.le hd0.le) hd0.le,
      ← ENNReal.ofReal_add (by positivity) hd0.le]
    congr 1; ring
  exact (add_le_add (add_le_add_right Hbad' _) Hbad').trans (E.trans_le (ENNReal.ofReal_le_ofReal hdε))

end
end Janson

