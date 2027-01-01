import RealModel

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode

def exponent (j:ℕ):ℕ:=2^j-1
lemma exponent_succ (j:ℕ):exponent j+1=2^j:= Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
lemma exponent_inj:Function.Injective exponent:=by
  intro i j h; apply Nat.pow_right_injective (a:=2) (by norm_num); change 2^i=2^j; rw [←exponent_succ i,←exponent_succ j,h]
lemma exponent_ge (j:ℕ):j≤exponent j:=by
  induction j with
  | zero=>simp [exponent]
  | succ j ih=>
    unfold exponent at *
    rw [pow_succ]
    have H:0<2^j:=by positivity
    omega
lemma exponent_range (e:ℕ):e∈Set.range exponent↔powTwo (e+1):=by
  constructor
  · rintro ⟨j,rfl⟩; rw [exponent_succ]; exact powTwo_power j
  · intro h; refine ⟨val (e+1),?_⟩; unfold exponent; rw [←h]; omega
lemma localF_reindex (z:ℂ) (p:Nat.Primes):
    (∑' e:ℕ,localF z e/(p.val:ℂ)^e)=∑' j:ℕ,z^j/(p.val:ℂ)^(exponent j):=by
  have H:Function.support (fun e:ℕ=>localF z e/(p.val:ℂ)^e)⊆Set.range exponent:=by
    intro e he; apply (exponent_range e).mpr; by_contra hb; exact he (by simp [localF,hb])
  rw [←exponent_inj.tsum_eq H]; apply tsum_congr; intro j
  unfold localF localA; rw [exponent_succ,if_pos (powTwo_power j),val_pow_two]

def displayLocal (p:Nat.Primes) (z:ℂ):ℂ:=Complex.exp (z*(Real.log (1-1/(p.val:ℝ)):ℂ))*(∑' j:ℕ,z^j/(p.val:ℂ)^(exponent j))
theorem F_display (z:ℂ):F z=(∏' p:Nat.Primes,displayLocal p z)/Complex.Gamma z:=by
  change (∏' p:Nat.Primes,localFactor localF p z)/Complex.Gamma z=_
  congr 1; apply tprod_congr; intro p; unfold localFactor displayLocal; rw [localF_reindex]

def localSum (p:Nat.Primes) (z:ℂ):ℂ:=∑' e:ℕ,localF z e/(p.val:ℂ)^e
def S0 (p:Nat.Primes):ℝ:=∑' j:ℕ,1/(p.val:ℝ)^(exponent j)
def S1 (p:Nat.Primes):ℝ:=∑' j:ℕ,(j:ℝ)/(p.val:ℝ)^(exponent j)
lemma localSum_one (p:Nat.Primes):localSum p 1=(S0 p:ℂ):=by
  unfold localSum S0; rw [localF_reindex,Complex.ofReal_tsum]; push_cast; simp
lemma S0_pos (p:Nat.Primes):0<S0 p:=by
  have hp:(1:ℝ)<(p.val:ℝ):=by exact_mod_cast p.property.one_lt
  let q:ℝ:=1/(p.val:ℝ)
  have hq:0≤q:=by unfold q; positivity
  have hq1:q<1:=(div_lt_one (by positivity)).mpr hp
  have H:Summable (fun j:ℕ=>1/(p.val:ℝ)^(exponent j)):=by
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (summable_geometric_of_lt_one hq hq1)
    intro j; change 1/(p.val:ℝ)^(exponent j)≤q^j
    rw [←one_div_pow]; exact pow_le_pow_of_le_one hq hq1.le (exponent_ge j)
  have Hp:1≤S0 p:=by
    unfold S0
    have H0:=H.le_tsum 0 (fun _ _=>by positivity)
    simpa [exponent] using H0
  linarith
lemma localSum_deriv (ns:NormalSeriesPrior) (p:Nat.Primes):
    Differentiable ℂ (localSum p) ∧ deriv (localSum p) 1=(S1 p:ℂ):=by
  have H:=ns (fun e z=>localF z e/(p.val:ℂ)^e) (fun e=>(localF_diff e).div_const _) (local_norm_sum localF (fun _ _ hz e=>localF_radius hz e) p)
  refine ⟨H.1,?_⟩
  change deriv (fun z=>∑' e:ℕ,localF z e/(p.val:ℂ)^e) 1=(S1 p:ℂ)
  rw [(H.2 1).2]
  have he (e:ℕ): deriv (fun z:ℂ=>localF z e/(p.val:ℂ)^e) 1 = if powTwo (e+1) then (val (e+1):ℂ)/(p.val:ℂ)^e else 0:=by
    by_cases h:powTwo (e+1)
    · simp only [localF,h,if_true,localA]; rw [deriv_div_const,deriv_pow_field]; simp
    · simp [localF,h]
  simp_rw [he]
  have HS:Function.support (fun e:ℕ=>if powTwo (e+1) then (val (e+1):ℂ)/(p.val:ℂ)^e else 0)⊆Set.range exponent:=by
    intro e he; apply (exponent_range e).mpr; by_contra hb; exact he (by simp [hb])
  rw [←exponent_inj.tsum_eq HS]; unfold S1; rw [Complex.ofReal_tsum]; apply tsum_congr; intro j
  rw [exponent_succ,if_pos (powTwo_power j),val_pow_two]; push_cast; rfl

-- The explicit summands in the pinned value of c.
def localLog (p:Nat.Primes):ℝ:=Real.log (1-1/(p.val:ℝ))+S1 p/S0 p
lemma localFactor_one (p:Nat.Primes):localFactor localF p 1≠0:=by
  unfold localFactor; rw [show (∑' e:ℕ,localF 1 e/(p.val:ℂ)^e)=localSum p 1 by rfl,localSum_one]; exact mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (S0_pos p).ne')
lemma localLog_eq (ns:NormalSeriesPrior) (p:Nat.Primes):deriv (localFactor localF p) 1/localFactor localF p 1=(localLog p:ℂ):=by
  let L:ℂ:=(Real.log (1-1/(p.val:ℝ)):ℂ)
  let U:=Complex.exp L
  obtain ⟨hd,hder⟩:=localSum_deriv ns p
  have Hexp:HasDerivAt (fun z:ℂ=>Complex.exp (z*L)) (U*L) 1:=by
    have H:=((hasDerivAt_id (1:ℂ)).mul_const L).cexp
    simpa [U] using H
  have Hd:deriv (localFactor localF p) 1=U*L*(S0 p:ℂ)+U*(S1 p:ℂ):=by
    have H:=Hexp.mul ((hd 1).hasDerivAt)
    change HasDerivAt (localFactor localF p) _ 1 at H
    rw [localSum_one,hder,one_mul] at H
    exact H.deriv
  have H0:localFactor localF p 1=U*(S0 p:ℂ):=by unfold localFactor; rw [one_mul]; exact congrArg (fun z=>U*z) (localSum_one p)
  rw [Hd,H0]; unfold localLog; push_cast
  field_simp [show U≠0 from Complex.exp_ne_zero _,show (S0 p:ℂ)≠0 by exact_mod_cast (S0_pos p).ne']; ring

-- Classical gamma identity (DLMF 5.7.4; Mathlib's uncached
-- NumberTheory.Harmonic.GammaDeriv.hasDerivAt_Gamma_one).
def gamma : ℝ := limUnder atTop (fun n:ℕ=>(∑ j∈range n,(1:ℝ)/((j:ℝ)+1))-Real.log n)
def GammaEulerPrior : Prop := HasDerivAt Complex.Gamma (-(gamma:ℂ)) 1

theorem constant_series (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior)
    (gp:GammaEulerPrior):Summable (fun p:Nat.Primes=>|localLog p|) ∧ c=gamma+∑' p:Nat.Primes,localLog p:=by
  let P:ℂ→ℂ:=fun z=>∏' p:Nat.Primes,localFactor localF p z
  have H:=normal_product ns np bin localF localF_zero localF_one (fun _ _ hz e=>localF_radius hz e) localF_diff
  have HD:=H.2.2 1 localFactor_one
  have HP:P 1≠0:=HD.1
  have HS:Summable (fun p:Nat.Primes=>‖deriv (localFactor localF p) 1/localFactor localF p 1‖):=HD.2.1
  simp_rw [localLog_eq ns,Complex.norm_real,Real.norm_eq_abs] at HS
  refine ⟨HS,?_⟩
  have Hd:deriv F 1=deriv P 1+P 1*(gamma:ℂ):=by
    change deriv (fun z=>P z/Complex.Gamma z) 1=_
    have HT:=((H.1 1).hasDerivAt.div gp (by rw [Complex.Gamma_one]; exact one_ne_zero)).deriv
    change deriv (fun z=>P z/Complex.Gamma z) 1=_ at HT
    simpa [P,Complex.Gamma_one,sub_neg_eq_add] using HT
  have F1:F 1=P 1:=by change P 1/Complex.Gamma 1=P 1; rw [Complex.Gamma_one,div_one]
  unfold c; rw [Hd,F1,add_div,show P 1*(gamma:ℂ)/P 1=(gamma:ℂ) by field_simp [HP],HD.2.2,Complex.add_re]
  simp_rw [localLog_eq ns,←Complex.ofReal_tsum,Complex.ofReal_re]; ring
-- The full complex quotient is real, rather than only defining its real part.
theorem c_complex (ns:NormalSeriesPrior) (np:NormalProductPrior) (bin:BinomialPrior)
    (gp:GammaEulerPrior):deriv F 1/F 1=(c:ℂ):=by
  let P:ℂ→ℂ:=fun z=>∏' p:Nat.Primes,localFactor localF p z
  have H:=normal_product ns np bin localF localF_zero localF_one (fun _ _ hz e=>localF_radius hz e) localF_diff
  have HD:=H.2.2 1 localFactor_one
  have HP:P 1≠0:=HD.1
  have Hd:deriv F 1=deriv P 1+P 1*(gamma:ℂ):=by
    change deriv (fun z=>P z/Complex.Gamma z) 1=_
    have HT:=((H.1 1).hasDerivAt.div gp (by rw [Complex.Gamma_one]; exact one_ne_zero)).deriv
    change deriv (fun z=>P z/Complex.Gamma z) 1=_ at HT
    simpa [P,Complex.Gamma_one,sub_neg_eq_add] using HT
  have F1:F 1=P 1:=by change P 1/Complex.Gamma 1=P 1; rw [Complex.Gamma_one,div_one]
  have HQ:= (constant_series ns np bin gp).2
  rw [Hd,F1,add_div,show P 1*(gamma:ℂ)/P 1=(gamma:ℂ) by field_simp [HP],HD.2.2]
  simp_rw [localLog_eq ns,←Complex.ofReal_tsum]
  -- Avoid rewriting the abbreviation c inside the left-hand side.
  have Hc:(c:ℂ)=((gamma+∑' p:Nat.Primes,localLog p : ℝ):ℂ):=congrArg Complex.ofReal HQ
  rw [Hc,Complex.ofReal_add]; ring
end DivisorMode
