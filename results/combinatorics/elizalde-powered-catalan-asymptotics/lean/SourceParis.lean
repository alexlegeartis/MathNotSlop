import ParisShift
namespace PoweredCatalan
open Filter Topology Real TouchPeak
noncomputable section

/-- Definition of the Touchard polynomials at x=e by Paris §1 Eq. (1.1). -/
def touchard (n:ℕ) : ℝ := exp (-exp 1) * ∑' j:ℕ, ((j:ℝ)^n*exp (j:ℝ))/fac j

/-- Paris §3.1 Theorem 1 Eq. (3.5), leading term at x=e and N=n+1.
The saddle parameter is log(h(n+1))-1, and N / w = h(n+1). -/
def ParisSource : Prop := Tendsto (fun n:ℕ =>
  touchard n * √(2*π*((n:ℝ)+1)*log (h (n+1))) * (log (h (n+1))-1)^n /
    (fac n * exp (-exp 1+h (n+1)))) atTop (𝓝 1)

lemma touchard_sm {n:ℕ} (hn:0<n) : touchard n=exp (-exp 1)*sm n := by
  let A (j:ℕ) : ℝ := ((j:ℝ)^n*exp (j:ℝ))/fac j
  have E : (∑' j:ℕ,A j)=A 0+∑' j:ℕ,A (j+1) :=
    tsum_eq_zero_add' ((summable_nat_add_iff 1).2 (exp_moment_sum n))
  have h0 : A 0=0 := by unfold A;rw [Nat.cast_zero,zero_pow hn.ne',zero_mul,zero_div]
  unfold touchard
  change exp (-exp 1)*(∑' j,A j)=_
  rw [E,h0,zero_add]
  congr 1
  unfold sm
  apply tsum_congr;intro j
  unfold A ew atom
  ring

lemma source_to_raw (H:ParisSource) : ParisRaw := by
  unfold ParisSource at H
  unfold ParisRaw
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [touchard_sm hn,exp_add]
  field_simp [Real.exp_ne_zero, (fac_pos n).ne']
end
end PoweredCatalan
