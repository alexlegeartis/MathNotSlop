import Kernel
import Peeling
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace StudentMix

-- DLMF §2.1(iii), after a Poincaré expansion has a positive leading
-- constant, its real power again has an integer-step expansion.
def PowerExpansionPrior : Prop :=
  ∀ (f:ℕ→ℝ) (e:Expansion f),0<e.coefficient 0→∀ r:ℝ,
    Nonempty (Expansion (fun n=>f n^r))

def Expansion.scale {f:ℕ→ℝ} (e:Expansion f) (w:ℝ):
    Expansion (fun n=>w*f n) where
  coefficient:=fun j=>w*e.coefficient j
  residual:=fun j n=>w*e.residual j n
  base:=by rw [e.base]
  lim:=fun j=>tendsto_const_nhds.mul (e.lim j)
  step:=by intro j n; rw [e.step]; ring

lemma Expansion.congr_coeff {f g:ℕ→ℝ} (e:Expansion f) (h:f=g) (j:ℕ):
    (e.congr h).coefficient j=e.coefficient j:=by subst g; rfl

def Mlevel (ν c:ℝ):ℝ := 1/2+c*(ν-1/2)
def prefactor (ν c:ℝ):ℝ := c^(-c*(ν-1/2))
def targetNorm (ν c:ℝ) (n:ℕ):ℝ := prefactor ν c*(own ν (time n/c))^c

lemma prefactor_pos (ν:ℝ) {c:ℝ} (hc:0<c):0<prefactor ν c:=
  Real.rpow_pos_of_pos hc _

lemma own_nonneg (ν t:ℝ):0≤own ν t:=mul_nonneg (coef_nonneg ν) (RInt_nonneg ν t)

lemma normalize_kernel (h:LargePrior) (L x:ℝ) (n:ℕ):
    (actualKernel h).atLevel L x n=
      Real.exp (time n)*time n^(1/2-L)*k x (time n):=by
  let t:=time n
  have ht:0<t:=time_pos n
  change own x t*t^(x-L)=Real.exp t*t^(1/2-L)*k x t
  rw [k_posarg ht]
  have HE:Real.exp t*Real.exp (-t)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have HP:t^(1/2-L)*t^(x-1/2)=t^(x-L):=by rw [←Real.rpow_add ht]; congr 1; ring
  calc own x t*t^(x-L)=(Real.exp t*Real.exp (-t))*(t^(1/2-L)*t^(x-1/2))*own x t:=by rw [HE,HP,one_mul]; ring
    _=_:=by ring

lemma normalize_target (ν:ℝ) {c:ℝ} (hc:0<c) (n:ℕ):
    Real.exp (time n)*time n^(1/2-Mlevel ν c)*(k ν (time n/c))^c=targetNorm ν c n:=by
  let t:=time n
  have ht:0<t:=time_pos n
  have hv:0<t/c:=div_pos ht hc
  change Real.exp t*t^(1/2-Mlevel ν c)*(k ν (t/c))^c=prefactor ν c*(own ν (t/c))^c
  rw [k_posarg hv,Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)) (own_nonneg ν _),
    Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hv.le _),
    ←Real.exp_mul,←Real.rpow_mul hv.le]
  have he:-(t/c)*c= -t:=by field_simp [hc.ne']
  rw [he,Real.div_rpow ht.le hc.le]
  have hm:1/2-Mlevel ν c= -( (ν-1/2)*c):=by unfold Mlevel; ring
  rw [hm,Real.rpow_neg ht.le]
  unfold prefactor
  have hh: -c*(ν-1/2)= -((ν-1/2)*c):=by ring
  rw [hh,Real.rpow_neg hc.le]
  have hE:Real.exp t*Real.exp (-t)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hpow:(t^((ν-1/2)*c))≠0:=(Real.rpow_pos_of_pos ht _).ne'
  have hexp:Real.exp (-t)≠0:=(Real.exp_pos _).ne'
  have hcpow:c^((ν-1/2)*c)≠0:=(Real.rpow_pos_of_pos hc _).ne'
  calc _ = (Real.exp t*Real.exp (-t))*((t^((ν-1/2)*c))⁻¹*t^((ν-1/2)*c))*(c^((ν-1/2)*c))⁻¹*(own ν (t/c))^c:=by field_simp [hpow,hcpow]
    _=_:=by rw [hE,inv_mul_cancel₀ hpow]; ring

-- Literal Fourier mixture identity with actual probability measure over
-- degrees of freedom. Integrability is automatic from the usual CF bound.
def CFEquation (ν c:ℝ) (μ:Measure ℝ):Prop :=
  ∀ u:ℝ,0<u→Integrable (fun x=>k x (c*u)) μ∧
      (∫ x,k x (c*u) ∂μ)=(k ν u)^c

lemma contribution_integrable (h:LargePrior) {ν c:ℝ} (hc:0<c)
    (μ:Measure ℝ) (hm:CFEquation ν c μ) (L:ℝ) (n:ℕ):
    Integrable (fun x=>(actualKernel h).atLevel L x n) μ:=by
  have H:0<time n/c:=div_pos (time_pos n) hc
  obtain ⟨hi,_⟩:=hm _ H
  have he:c*(time n/c)=time n:=by field_simp [hc.ne']
  simp_rw [he] at hi
  simp_rw [normalize_kernel h]
  exact hi.const_mul _

lemma contribution_target (h:LargePrior) {ν c:ℝ} (hc:0<c)
    (μ:Measure ℝ) (hm:CFEquation ν c μ):
    Contribution (actualKernel h) μ (Mlevel ν c)=targetNorm ν c:=by
  funext n
  unfold Contribution
  simp_rw [normalize_kernel h]
  rw [integral_const_mul]
  have H:0<time n/c:=div_pos (time_pos n) hc
  obtain ⟨_,he⟩:=hm _ H
  have He:c*(time n/c)=time n:=by field_simp [hc.ne']
  rw [He] at he
  rw [he,normalize_target ν hc]

lemma target_expansion (h:LargePrior) (hp:PowerExpansionPrior) {ν c:ℝ}
    (hν:0<ν) (hc:0<c):
    ∃ e:Expansion (targetNorm ν c),0<e.coefficient 0:=by
  obtain ⟨e,he⟩:=h ν hν (1/c) (by positivity)
  have he0:0<e.coefficient 0:=by rw [he]; exact mul_pos (coef_pos hν) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨p⟩:=hp _ e he0 c
  have Hl:Tendsto (fun n=>own ν (1/c*time n)^c) atTop (𝓝 ((e.coefficient 0)^c)):=
    (Real.continuousAt_rpow_const _ _ (Or.inl he0.ne')).tendsto.comp e.head
  have Hco:=tendsto_nhds_unique p.head Hl
  let r:=p.scale (prefactor ν c)
  have Hr:r.coefficient 0>0:=by
    change 0<prefactor ν c*p.coefficient 0
    rw [Hco]
    exact mul_pos (prefactor_pos ν hc) (Real.rpow_pos_of_pos he0 _)
  have Hfun:(fun n=>prefactor ν c*own ν (1/c*time n)^c)=targetNorm ν c:=by
    funext n
    unfold targetNorm
    rw [one_div,mul_comm (c⁻¹),←div_eq_mul_inv]
  refine ⟨r.congr Hfun,?_⟩
  rw [Expansion.congr_coeff]; exact Hr

theorem arbitrary_mixture_grid (h:LargePrior) (hp:PowerExpansionPrior)
    {ν c:ℝ} (hν:0<ν) (hc:0<c) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hpos:∀ᵐ x ∂μ,0<x) (hm:CFEquation ν c μ):
    (0<Mlevel ν c∧0<μ.real {Mlevel ν c})∧
      ∃ N:ℕ,∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=Mlevel ν c-j:=by
  obtain ⟨e,he⟩:=target_expansion h hp hν hc
  have Heq:=contribution_target h hc μ hm
  let e':=e.congr Heq.symm
  have he':0<e'.coefficient 0:=by
    change 0<(e.congr Heq.symm).coefficient 0
    rw [Expansion.congr_coeff]; exact he
  have hi:=contribution_integrable h hc μ hm (Mlevel ν c)
  exact ⟨top_mass_positive _ μ hpos hi e' he',finite_grid _ μ _ hpos hi e'⟩

end StudentMix
