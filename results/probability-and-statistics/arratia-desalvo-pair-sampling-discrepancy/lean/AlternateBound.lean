import AltMoments
import BlockCS
import Cube
import BlockSize
import AltEnd

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators
namespace PairSampling

lemma square_mass_relation (p:Dist) (B:Set ℕ) : mass (fun i=>p.p i^2) B=mass (squareDist p).p B*sqTotal p := by
  have he : mask (squareDist p).p B=(fun i=>mask (fun j=>p.p j^2) B i/sqTotal p):=by
    funext i; by_cases h:i∈B <;> simp [mask,h,squareDist]
  unfold mass; rw [he,tsum_div_const]; field_simp [(sqTotal_pos p).ne']
lemma mass_square_upper (p:Dist) (B:Set ℕ) : mass (fun i=>p.p i^2) B≤sqTotal p := mass_le_total (fun _=>sq_nonneg _) (sq_summable p) B
lemma mass_sq_dist_le_one (p:Dist) (B:Set ℕ) : mass (squareDist p).p B≤1 := (mass_le_total (squareDist p).nonneg (squareDist p).total.summable B).trans_eq (squareDist p).total.tsum_eq
lemma block_mean_bounds {p:Dist} {P:SamplingLaw} [IsProbabilityMeasure P] (h:IID p P) (B:Set ℕ) {m:ℕ}
    (hm:1≤(m:ℝ)) (hlo:1/2≤(m:ℝ)*Real.sqrt (sqTotal p)) (hhi:(m:ℝ)*Real.sqrt (sqTotal p)≤1) :
    mass (squareDist p).p B/4≤(∫ω,countEdges B m ω ∂P) ∧ (∫ω,countEdges B m ω ∂P)≤mass (squareDist p).p B := by
  let b:=mass (squareDist p).p B
  have hb:=mass_nonneg (squareDist p).nonneg B
  have hS:0<sqTotal p:=sqTotal_pos p
  have l : (1:ℝ)/4≤(m:ℝ)^2*sqTotal p := by
    have H:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hlo 2
    rw [mul_pow,Real.sq_sqrt hS.le] at H; norm_num at H; exact H
  have u : (m:ℝ)^2*sqTotal p≤1 := by
    have H:=pow_le_pow_left₀ (show 0≤(m:ℝ)*Real.sqrt (sqTotal p) by positivity) hhi 2
    rw [mul_pow,Real.sq_sqrt hS.le,one_pow] at H; exact H
  rw [count_mean h,square_mass_relation]
  change b/4≤(m:ℝ)^2*(b*sqTotal p) ∧ (m:ℝ)^2*(b*sqTotal p)≤b
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right l hb]
  · nlinarith [mul_le_mul_of_nonneg_right u hb]
lemma block_second_bound {p:Dist} {P:SamplingLaw} [IsProbabilityMeasure P] (h:IID p P) (B:Set ℕ) {m:ℕ}
    (hm:1≤(m:ℝ)) (hhi:(m:ℝ)*Real.sqrt (sqTotal p)≤1) :
    (∫ω,countEdges B m ω^2 ∂P)≤4 := by
  let S:=sqTotal p
  let q:=Real.sqrt S
  let X:=mass (fun i=>p.p i^2) B
  let C:=mass (fun i=>p.p i^3) B
  have hS:0<S:=sqTotal_pos p
  have hq:0<q:=Real.sqrt_pos.mpr hS
  have hqq:q^2=S:=Real.sq_sqrt hS.le
  have hX:0≤X:=mass_nonneg (fun _=>sq_nonneg _) B
  have hC:0≤C:=mass_nonneg (fun i=>pow_nonneg (p.nonneg i) _) B
  have hXu:X≤S:=mass_square_upper p B
  have hCu:C≤q*S:=cube_mass_bound p B
  have hm0:0≤(m:ℝ):=by positivity
  have hm1:0≤(m:ℝ)-1:=by linarith
  have hpow (d:ℕ) : ((m:ℝ)*q)^d≤1:=by simpa using pow_le_pow_left₀ (mul_nonneg hm0 hq.le) hhi d
  have H1:(m:ℝ)^2*X≤1 := by
    calc
      _≤(m:ℝ)^2*S:=mul_le_mul_of_nonneg_left hXu (by positivity)
      _=((m:ℝ)*q)^2:=by rw [mul_pow,hqq]
      _≤_:=hpow 2
  have H2:(m:ℝ)^2*((m:ℝ)-1)*C≤1 := by
    calc
      _≤(m:ℝ)^2*((m:ℝ)-1)*(q*S):=mul_le_mul_of_nonneg_left hCu (by positivity)
      _≤(m:ℝ)^3*(q*S):=by
        have H:=mul_le_mul_of_nonneg_right (show (m:ℝ)-1≤m by linarith) (show 0≤(m:ℝ)^2*(q*S) by positivity)
        nlinarith
      _=((m:ℝ)*q)^3:=by rw [←hqq,mul_pow]; ring
      _≤_:=hpow 3
  have H3:(m:ℝ)^2*((m:ℝ)-1)^2*X^2≤1 := by
    calc
      _≤(m:ℝ)^2*(m:ℝ)^2*S^2:=by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm1 (by linarith) 2) (sq_nonneg _)) (pow_le_pow_left₀ hX hXu 2) (sq_nonneg _) (by positivity)
      _=((m:ℝ)*q)^4:=by rw [←hqq,mul_pow]; ring
      _≤_:=hpow 4
  rw [count_second h]
  change (m:ℝ)^2*X+2*(m:ℝ)^2*((m:ℝ)-1)*C+(m:ℝ)^2*((m:ℝ)-1)^2*X^2≤4
  linarith

theorem alternating_bound {p y:Dist} {P:SamplingLaw} (h:AltSpec p y P) : discrepancy (squareDist p) y≤255/256 := by
  letI : IsProbabilityMeasure P:=⟨h.1.1⟩
  obtain ⟨m,hm,hlo,hhi⟩:=chooseBlockSize (sqTotal_pos p) (sqTotal_le_one p)
  apply altEnd h m
  · intro B
    have H := AlternatingBound.blockCS (count_int P B m) (count_sq_int P B m)
      (show MeasurableSet {ω|0<countEdges B m ω} by rw [count_pos_block]; exact block_meas B m)
      (mass_nonneg (squareDist p).nonneg B) (block_mean_bounds h.1 B hm hlo hhi).1 (block_second_bound h.1 B hm hhi)
    rwa [count_pos_block] at H
  · intro B
    exact (block_prob_le_mean P B m).trans (block_mean_bounds h.1 B hm hlo hhi).2
end PairSampling
