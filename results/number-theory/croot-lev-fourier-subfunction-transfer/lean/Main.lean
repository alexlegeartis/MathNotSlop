import Witness
open Real Complex
namespace CrootLev
noncomputable section

/-- The complete quantitative theorem: one positive absolute c and one
cutoff, valid for every sufficiently large prime. -/
theorem croot_lev_rate : ∃ c : ℝ,0<c ∧ ∃ P : ℕ, ∀ p≥P, ∀ hp : p.Prime,
    @RateWitness p ⟨hp.ne_zero⟩ c := by
  obtain ⟨P,hP⟩:=exists_log_cutoff
  refine ⟨outputConstant,outputConstant_pos,P,?_⟩
  intro p hpp hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  exact witness_large (p:=p) (hP p hpp)

/-- Exact normalized negation of the original displayed implication at p.
Multiplication by p gives the authors' unnormalized Fourier transform. -/
def OriginalCounter (p : ℕ) [NeZero p] (ε A B : ℝ) : Prop :=
  ∃ f g h : ZMod p→ℝ,
    (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
    avg f=avg g ∧ 1/(Real.log p)^A<avg f ∧
    (∀ z≠0,‖hat f z-hat g z‖<Real.exp (-Real.sqrt (Real.log p))) ∧
    (∀ x,0≤h x ∧ h x≤f x) ∧ ε*avg f≤avg h ∧
    ∀ h0 : ZMod p→ℝ,(∀ x,0≤h0 x ∧ h0 x≤g x)→∃ z≠0,1/(Real.log p)^B≤‖hat h z-hat h0 z‖

theorem rate_to_original {p : ℕ} [NeZero p] {c A B : ℝ} (H : RateWitness p c)
    (hA : 1/(Real.log p)^A<1/2) (hB : 1/(Real.log p)^B≤c/(Real.log p*Real.log (Real.log p))) :
  OriginalCounter p (1/100) A B := by
  obtain ⟨f,g,h,hf,hg,hfm,hgm,hfg,hh,hhm,hsep⟩:=H
  refine ⟨f,g,h,hf,hg,hfm.trans hgm.symm,by rwa [hfm],fun z hz=>hfg z,hh,?_,?_⟩
  · rw [hfm]; linarith
  · intro h0 hh0
    obtain ⟨z,hz,hbound⟩:=hsep h0 hh0
    exact ⟨z,hz,hB.trans hbound⟩

theorem exists_log_bound (u : ℝ) : ∃ P : ℕ, ∀ p≥P, u≤Real.log p := by
  use ⌈Real.exp u⌉₊
  intro p hp
  have H := (Nat.le_ceil (Real.exp u)).trans (show (⌈Real.exp u⌉₊:ℝ)≤p by exact_mod_cast hp)
  have Hlog:=Real.log_le_log (Real.exp_pos _) H
  rwa [Real.log_exp] at Hlog

/-- Every fixed positive A and B>1 is refuted, not merely one B=2. -/
theorem croot_lev_problem_7_7 (A B : ℝ) (hA : 0<A) (hB : 1<B) :
  ∃ P : ℕ,∀ p≥P,∀ hp : p.Prime,@OriginalCounter p ⟨hp.ne_zero⟩ (1/100) A B := by
  let c:=outputConstant
  let d:=(B-1)/2
  have hc : 0<c:=outputConstant_pos
  have hd : 0<d:=by dsimp [d]; linarith
  let U:=max (1000000:ℝ) (max (Real.exp (Real.log 4/A)) (Real.exp (Real.log (2/(c*d))/d)))
  obtain ⟨P,hP⟩:=exists_log_bound U
  refine ⟨P,?_⟩
  intro p hp hpPrime
  letI : NeZero p := ⟨hpPrime.ne_zero⟩
  letI : Fact p.Prime := ⟨hpPrime⟩
  let u:=Real.log p
  have hU : U≤u:=hP p hp
  have hu : 1000000≤u:=(le_max_left _ _).trans hU
  have hu0 : 0<u:=by linarith
  have hlogu : 0<Real.log u:=by linarith [log_log_ge_one hu]
  have HAu : Real.exp (Real.log 4/A)≤u:=(le_max_left _ _).trans ((le_max_right _ _).trans hU)
  have HAd := Real.log_le_log (Real.exp_pos _) HAu
  rw [Real.log_exp] at HAd
  have HApow : 4≤u^A := (Real.le_rpow_iff_log_le (by norm_num) hu0).mpr (by have H:=(div_le_iff₀ hA).mp HAd; simpa [mul_comm] using H)
  have HsmallA : 1/u^A<1/2:=by
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos hu0 _)).mpr
    linarith
  have Hdu : Real.exp (Real.log (2/(c*d))/d)≤u:=(le_max_right _ _).trans ((le_max_right _ _).trans hU)
  have Hdl := Real.log_le_log (Real.exp_pos _) Hdu
  rw [Real.log_exp] at Hdl
  have Hd2 : 0<2/(c*d):=by positivity
  have Hdpow : 2/(c*d)≤u^d:=(Real.le_rpow_iff_log_le Hd2 hu0).mpr (by
    have H:=(div_le_iff₀ hd).mp Hdl
    simpa [mul_comm] using H)
  have Hcu : 1/d≤c*u^d:=by
    apply (div_le_iff₀ hd).mpr
    have H:=(div_le_iff₀ (mul_pos hc hd)).mp Hdpow
    nlinarith
  have Hdlog : Real.log u≤u^d/d:=Real.log_le_rpow_div hu0.le hd
  have Hpowers : u*(u^d*(u^d))=u^B := by
    calc u*(u^d*(u^d))=u^((1:ℝ)+(d+d)):=by simp only [Real.rpow_add hu0,Real.rpow_one]
         _ = u^B := by congr 1; dsimp [d]; ring
  have Hcomp : u*Real.log u≤c*u^B := by
    calc _ ≤ u*(u^d/d):=mul_le_mul_of_nonneg_left Hdlog hu0.le
         _ = u*(u^d*(1/d)):=by ring
         _ ≤ u*(u^d*(c*u^d)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Hcu (Real.rpow_nonneg hu0.le _)) hu0.le
         _ = _ := by rw [←Hpowers]; ring
  have HsmallB : 1/u^B≤c/(u*Real.log u):=by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hu0 _) (mul_pos hu0 hlogu)).mpr
    linarith
  exact rate_to_original (witness_large hu) HsmallA HsmallB

/-- Exact source unnormalized complex Fourier transform. -/
def rawHat {p : ℕ} [NeZero p] (f : ZMod p→ℝ) (z : ZMod p) : ℂ :=
  ∑ x:ZMod p,(f x:ℂ)*Complex.exp (2*Real.pi*I*(z.val*x.val)/p)

theorem rawHat_scale {p : ℕ} [NeZero p] (f : ZMod p→ℝ) (z : ZMod p) :
  rawHat f z=(p:ℂ)*hat f z := by
  rw [hat_formula,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p : (p:ℂ)≠0),one_mul]
  rfl

theorem rawHat_mass {p : ℕ} [NeZero p] (f : ZMod p→ℝ) :
  (rawHat f 0).re=(p:ℝ)*avg f := by
  rw [rawHat_scale,hat_zero]
  simp [Complex.mul_re]

theorem rawHat_diff_norm {p : ℕ} [NeZero p] (f g : ZMod p→ℝ) (z : ZMod p) :
  ‖rawHat f z-rawHat g z‖=(p:ℝ)*‖hat f z-hat g z‖ := by
  rw [rawHat_scale,rawHat_scale,←mul_sub,norm_mul,Complex.norm_natCast]

/-- The literal original unnormalized threshold and every nonzero frequency. -/
def OriginalCounterRaw (p : ℕ) [NeZero p] (ε A B : ℝ) : Prop :=
  ∃ f g h : ZMod p→ℝ,
    (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
    rawHat f 0=rawHat g 0 ∧ (p:ℝ)/(Real.log p)^A<(rawHat f 0).re ∧
    (∀ z≠0,‖rawHat f z-rawHat g z‖<(p:ℝ)*Real.exp (-Real.sqrt (Real.log p))) ∧
    (∀ x,0≤h x ∧ h x≤f x) ∧ ε*(rawHat f 0).re≤(rawHat h 0).re ∧
    ∀ h0 : ZMod p→ℝ,(∀ x,0≤h0 x ∧ h0 x≤g x)→∃ z≠0,(p:ℝ)/(Real.log p)^B≤‖rawHat h z-rawHat h0 z‖

theorem original_raw_conversion {p : ℕ} [NeZero p] {ε A B : ℝ} (H : OriginalCounter p ε A B) :
    OriginalCounterRaw p ε A B := by
  obtain ⟨f,g,h,hf,hg,hfm,hgm,hfg,hh,hhm,hsep⟩:=H
  refine ⟨f,g,h,hf,hg,?_,?_,?_,hh,?_,?_⟩
  · rw [rawHat_scale,rawHat_scale,hat_zero,hat_zero,hfm]
  · rw [rawHat_mass,←mul_one_div]
    exact mul_lt_mul_of_pos_left hgm (by exact_mod_cast NeZero.pos p)
  · intro z hz
    rw [rawHat_diff_norm]
    exact mul_lt_mul_of_pos_left (hfg z hz) (by exact_mod_cast NeZero.pos p)
  · rw [rawHat_mass,rawHat_mass,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hhm (Nat.cast_nonneg _)
  · intro h0 hh0
    obtain ⟨z,hz,hbound⟩:=hsep h0 hh0
    refine ⟨z,hz,?_⟩
    rw [rawHat_diff_norm,←mul_one_div]
    exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

theorem croot_lev_problem_7_7_raw (A B : ℝ) (hA : 0<A) (hB : 1<B) :
  ∃ P : ℕ,∀ p≥P,∀ hp : p.Prime,@OriginalCounterRaw p ⟨hp.ne_zero⟩ (1/100) A B := by
  obtain ⟨P,hP⟩ := croot_lev_problem_7_7 A B hA hB
  refine ⟨P,?_⟩
  intro p hp hprim
  letI : NeZero p := ⟨hprim.ne_zero⟩
  exact original_raw_conversion (hP p hp hprim)

#print axioms CrootLev.croot_lev_rate
#print axioms CrootLev.croot_lev_problem_7_7
#print axioms CrootLev.croot_lev_problem_7_7_raw
#print axioms CrootLev.rawHat_scale
#print axioms CrootLev.witness_large
#print axioms CrootLev.pairing
#print axioms CrootLev.dyadicPoly_normalized
#print axioms CrootLev.block_hat_bound
#print axioms CrootLev.parity_relu_exact
#print axioms CrootLev.rawMask_mass
#print axioms CrootLev.smoothed_spectral_l1
#print axioms CrootLev.smoothed_block_error
#print axioms CrootLev.assemble_mask

end
end CrootLev
