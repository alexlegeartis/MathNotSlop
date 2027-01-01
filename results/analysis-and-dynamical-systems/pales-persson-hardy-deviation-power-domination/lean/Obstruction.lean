import Growth
import Tail
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace HardyDev
noncomputable section

/-- The critical logarithmic tail violates every positive subcritical
power bound. An explicit exponential test and the third term of the
exponential series suffice; no special logarithmic asymptotic is assumed. -/
theorem no_power_growth {a:ℝ}(ha:0<a){r:ℝ}(hr:0<r)(hr1:r<1):
    ¬PowerGrowth (gen a ha) r:=by
  rintro ⟨K,T,hK,hT,h⟩
  let C:ℝ:=K/k a+1/(b a)^2
  have Kp:=k_pos ha
  have Bp:=b_pos ha
  have Cp:0<C:=add_pos_of_nonneg_of_pos (div_nonneg hK Kp.le) (by positivity)
  have rp:0<1-r:=by linarith
  let s:ℝ:=max (b a) (max T (24*C/(1-r)^3+1))
  have sB:b a≤s:=le_max_left _ _
  have sT:T≤s:=(le_max_left _ _).trans (le_max_right _ _)
  have sR:24*C/(1-r)^3+1≤s:=(le_max_right _ _).trans (le_max_right _ _)
  have sp:0<s:=Bp.trans_le sB
  have tT:T≤Real.exp s:=sT.trans (by linarith [Real.add_one_le_exp s])
  have t1:1≤Real.exp s:=Real.one_le_exp_iff.mpr sp.le
  have H:=h (Real.exp s) tT
  change raw a (Real.exp s)≤K*(Real.exp s)^r at H
  rw [raw_right a t1,tail,d,Real.log_exp,←Real.exp_mul] at H
  have D:0<(b a+s)^2:=pow_pos (add_pos Bp sp) _
  have E:0<Real.exp (s*r):=Real.exp_pos _
  have E1:1≤Real.exp (s*r):=Real.one_le_exp_iff.mpr (mul_nonneg sp.le hr.le)
  have G:k a*(Real.exp s/(b a+s)^2)≤(K+k a/(b a)^2)*Real.exp (s*r):=by
    calc
      _≤K*Real.exp (s*r)+k a/(b a)^2:=by
        rw [mul_sub,mul_one_div] at H
        linarith
      _≤_:=by
        have L:k a/(b a)^2*1≤k a/(b a)^2*Real.exp (s*r):=
          mul_le_mul_of_nonneg_left E1 (div_nonneg Kp.le (pow_nonneg Bp.le _))
        rw [add_mul]
        simpa using add_le_add_right L (K*Real.exp (s*r))
  have G':k a*Real.exp s≤(K+k a/(b a)^2)*Real.exp (s*r)*(b a+s)^2:=by
    have L:=mul_le_mul_of_nonneg_right G D.le
    rw [mul_assoc (k a),div_mul_cancel₀ _ D.ne'] at L
    exact L
  have EX:Real.exp (s*(1-r))*Real.exp (s*r)=Real.exp s:=by
    rw [←Real.exp_add]
    congr 1
    ring
  have A:k a*Real.exp (s*(1-r))≤(K+k a/(b a)^2)*(b a+s)^2:=by
    apply le_of_mul_le_mul_right _ E
    calc
      _=k a*Real.exp s:=by rw [mul_assoc,EX]
      _≤_:=G'.trans_eq (by ring)
  have A':Real.exp (s*(1-r))≤C*(b a+s)^2:=by
    calc
      _≤((K+k a/(b a)^2)*(b a+s)^2)/k a:=(le_div_iff₀ Kp).mpr (by simpa [mul_comm] using A)
      _=_:=by dsimp [C];field_simp [Kp.ne',Bp.ne']
  have B:(s*(1-r))^3/6≤Real.exp (s*(1-r)):=by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (s*(1-r)) (mul_nonneg sp.le rp.le) 3
  have D2:(b a+s)^2≤(2*s)^2:=pow_le_pow_left₀ (add_nonneg Bp.le sp.le) (by linarith) _
  have BB:(s*(1-r))^3/6≤C*(2*s)^2:=
    B.trans (A'.trans (mul_le_mul_of_nonneg_left D2 Cp.le))
  have Slt:24*C<(1-r)^3*s:=by
    have L:24*C/(1-r)^3<s:=by linarith
    have M:24*C<s*(1-r)^3:=(div_lt_iff₀ (pow_pos rp _)).mp L
    simpa [mul_comm] using M
  have CL:=mul_lt_mul_of_pos_right Slt (pow_pos sp 2)
  nlinarith [BB]

/-- The exact part of the classical power-mean ordering used here:
the upper exponent r is positive; the lower exponent p is arbitrary.
The normalization is the genuine mean over positive finite vectors.
Main instantiates this from a direct proof. -/
def PowerMeanOrdering:Prop:=
  ∀p r:ℝ,0<r→p≤r→∀n (x:Fin (n+1)→ℝ),Positive x→powerMean p x≤powerMean r x

theorem no_domination {a:ℝ}(ha:0<a)(prior:PowerMeanOrdering){p:ℝ}(hp:p<1):
    ¬Domination (gen a ha) p:=by
  intro H
  let r:ℝ:=(max 0 p+1)/2
  have P:max 0 p<1:=max_lt zero_lt_one hp
  have rpos:0<r:=by dsimp [r];linarith [le_max_left (0:ℝ) p]
  have r1:r<1:=by dsimp [r];linarith
  have pr:p≤r:=by
    dsimp [r]
    linarith [le_max_right (0:ℝ) p]
  obtain ⟨C,hC,H⟩:=H
  have R:Domination (gen a ha) r:=⟨C,hC,fun n x hx=>
    (H n x hx).trans (mul_le_mul_of_nonneg_left (prior p r rpos pr n x hx) hC.le)⟩
  exact no_power_growth ha rpos r1 (domination_implies_growth _ rpos R)

/-- For every real constant there is a specific positive finite vector
violating the proposed uniform bound. This is equivalent to unbounded
M/P because powerMean is positive. -/
theorem unbounded_comparison {a:ℝ}(ha:0<a)(prior:PowerMeanOrdering)
    {p:ℝ}(hp:p<1)(C:ℝ):
    ∃n:ℕ,∃x:Fin (n+1)→ℝ,Positive x ∧ C*powerMean p x<mean (gen a ha) n x:=by
  by_cases hC:0<C
  · by_contra! h
    exact no_domination ha prior hp ⟨C,hC,fun n x hx=>h n x hx⟩
  · let x:Fin (0+1)→ℝ:=fun _=>1
    have hx:Positive x:=fun i=>zero_lt_one
    exact ⟨0,x,hx,lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) (powerMean_pos x hx).le) (mean_spec (gen a ha) x hx).1⟩

end
end HardyDev
