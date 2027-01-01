import Tail
import Local
import Unique
noncomputable section
open Real Set Filter Topology MeasureTheory Finset
namespace StudentMix

-- Exact finite specialization of BV 2008, Thm. 3 p.7 (and its
-- Fourier equation (9)): m≥1 is essential, not the Cauchy case m=0.
def DiscretePrior : Prop :=
  ∀ (m:ℕ),0<m→∀ c:ℝ,0<c→∀ (J:ℕ) (w:ℕ→ℝ),
    (∀ j∈range (J+1),0≤w j)→
    (∀ u:ℝ,0<u→(k ((m:ℝ)+1/2) u)^c=
      ∑ j∈range (J+1),w j*k ((m:ℝ)+1/2+j) (c*u))→
    ∃ N:ℕ,c=N

lemma ascending_integral {μ:Measure ℝ} [IsFiniteMeasure μ] {ν:ℝ} {J:ℕ}
    (h:∀ᵐ x ∂μ,∃ j:ℕ,j≤J∧x=ν+j) (f:ℝ→ℝ):
    (∫ x,f x ∂μ)=∑ j∈range (J+1),μ.real {ν+(j:ℝ)}*f (ν+j):=by
  classical
  let g (j:ℕ):=({ν+(j:ℝ)}:Set ℝ).indicator (fun _=>f (ν+j))
  have hg (j:ℕ):Integrable (g j) μ:=(integrable_const _).indicator (measurableSet_singleton _)
  have he:f=ᵐ[μ] fun x=>∑ j∈range (J+1),g j x:=by
    filter_upwards [h] with x hx
    obtain ⟨j,hj,rfl⟩:=hx
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [g]
    · intro l _ hlj
      apply Set.indicator_of_notMem
      change ν+(j:ℝ)≠ν+(l:ℝ)
      intro eq; apply hlj; exact_mod_cast (show (l:ℝ)=j by linarith)
  rw [integral_congr_ae he,integral_finsetSum _ (fun j _=>hg j)]
  apply sum_congr rfl
  intro j _
  unfold g
  rw [integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul]

lemma not_integer_add {ν:ℝ} (hν:0<ν) (hn:∀ n:ℕ,2*ν≠n) (j:ℕ):
    ∀ l:ℕ,ν+j≠l:=by
  intro l eq
  have H:j≤l:=by exact_mod_cast (show (j:ℝ)≤l by linarith)
  apply hn (2*(l-j))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub H]
  linarith

lemma nonhalf_sum (S:SmallPrior) {ν c:ℝ} (hν:0<ν) (hc:0<c)
    (hn:∀ n:ℕ,2*ν≠n) (J:ℕ) (w:ℕ→ℝ):
    GermForm (2*ν) false (fun u=>∑ j∈range (J+1),w j*k (ν+j) (c*u)):=by
  apply germ_sum
  intro j _
  have hνj:0<ν+j:=by positivity
  have h:GeneratingGerm (2*(ν+j)) false (k (ν+j)):=S.noninteger _ hνj (not_integer_add hν hn j)
  have H:=h.toGerm
  rw [show 2*(ν+(j:ℝ))=2*ν+2*(j:ℝ) by ring] at H
  exact germ_mul (w:=w j) (scale_nonlog hc j H)

lemma integer_sum (S:SmallPrior) {m:ℕ} (hm:0<m) {c:ℝ} (hc:0<c) (J:ℕ) (w:ℕ→ℝ):
    GermForm (2*(m:ℝ)) true (fun u=>∑ j∈range (J+1),w j*k ((m:ℝ)+j) (c*u)):=by
  apply germ_sum
  intro j _
  have H:GeneratingGerm (2*((m+j:ℕ):ℝ)) true (k (m+j:ℕ)):=S.integer (m+j) (by omega)
  have H':GermForm (2*(m:ℝ)+2*(j:ℝ)) true (k ((m:ℝ)+j)):=by
    simpa [Nat.cast_add,mul_add] using H.toGerm
  exact germ_mul (w:=w j) (scale_log m j hc H')

def Allowed (ν c:ℝ):Prop :=
  c=1 ∨ ν=1/2 ∨ ∃ m N:ℕ,0<m∧0<N∧ν=(m:ℝ)+1/2∧c=N

lemma local_classification (S:SmallPrior) (B:DiscretePrior) {ν c:ℝ} (hν:0<ν) (hc:0<c)
    (J:ℕ) (w:ℕ→ℝ) (hw:∀ j∈range (J+1),0≤w j)
    (H:∀ u:ℝ,0<u→(k ν u)^c=∑ j∈range (J+1),w j*k (ν+j) (c*u)):
    Allowed ν c:=by
  by_cases hn:∀ n:ℕ,2*ν≠n
  · have hgen:=S.noninteger ν hν (by simpa using not_integer_add hν hn 0)
    have hsum:=nonhalf_sum S hν hc hn J w
    have H' : GermForm (2*ν) false (fun u=>k ν u^c):=
      germ_congr hsum (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (H u hu).symm)
    exact Or.inl (no_nonhalf_germ hν hc hn hgen H')
  · push_neg at hn
    obtain ⟨n,he⟩:=hn
    let m:=n/2
    by_cases hEven:n%2=0
    · have hN:n=2*m:=by unfold m; omega
      have hcast:(n:ℝ)=2*(m:ℝ):=by exact_mod_cast hN
      have hνm:ν=(m:ℝ):=by linarith
      have hm:0<m:=by exact_mod_cast (show (0:ℝ)<m by rw [←hνm]; exact hν)
      have hgen:=S.integer m hm
      have hsum:=integer_sum S hm hc J w
      rw [hνm] at H
      have H' : GermForm (2*(m:ℝ)) true (fun u=>k (m:ℝ) u^c):=
        germ_congr hsum (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (H u hu).symm)
      exact Or.inl (no_integer_germ hm hc hgen H')
    · have hN:n=2*m+1:=by unfold m; omega
      have hcast:(n:ℝ)=2*(m:ℝ)+1:=by exact_mod_cast hN
      have hνm:ν=(m:ℝ)+1/2:=by linarith
      by_cases hm:m=0
      · exact Or.inr (Or.inl (by simp [hνm,hm]))
      · have hm':0<m:=Nat.pos_of_ne_zero hm
        rw [hνm] at H
        obtain ⟨N,hN⟩:=B m hm' c hc J w hw H
        have hN0:0<N:=by exact_mod_cast (show (0:ℝ)<N by rw [←hN]; exact hc)
        exact Or.inr (Or.inr ⟨m,N,hm',hN0,hνm,hN⟩)

theorem necessary_classification (h:LargePrior) (P:PowerExpansionPrior) (F:FourierPrior)
    (T:TailPrior) (S:SmallPrior) (B:DiscretePrior) (d:ℕ) {ν c:ℝ}
    (hν:0<ν) (hc:0<c) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hp:∀ᵐ x ∂μ,0<x) (H:DensityEquation d ν c μ):
    Allowed ν c ∧ ∃ J:ℕ,Mlevel ν c=ν+J ∧
      0<μ.real {ν}∧0<μ.real {Mlevel ν c}∧∀ᵐ x ∂μ,∃ j:ℕ,j≤J∧x=ν+j:=by
  have hcf:=density_to_cf F d hν hc μ hp H
  obtain ⟨⟨hM,hTop⟩,N,hgrid⟩:=arbitrary_mixture_grid h P hν hc μ hp hcf
  obtain ⟨J,hJ,hMJ,hBottom,hmax,hAsc⟩:=align_grid T d hν hc μ hp H hgrid
  let w:ℕ→ℝ:=fun j=>μ.real {ν+(j:ℝ)}
  have hw:∀ j∈range (J+1),0≤w j:=fun j _=>measureReal_nonneg
  have Hcf:∀ u:ℝ,0<u→(k ν u)^c=∑ j∈range (J+1),w j*k (ν+j) (c*u):=by
    intro u hu
    rw [←(hcf u hu).2,ascending_integral hAsc]
  exact ⟨local_classification S B hν hc J w hw Hcf,⟨J,hMJ,hBottom,hTop,hAsc⟩⟩

theorem mixture_unique (h:LargePrior) (P:PowerExpansionPrior) (F:FourierPrior)
    (d:ℕ) {ν c:ℝ} (hν:0<ν) (hc:0<c)
    (μ μ':Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hp:∀ᵐ x ∂μ,0<x) (hp':∀ᵐ x ∂μ',0<x)
    (H:DensityEquation d ν c μ) (H':DensityEquation d ν c μ'):μ=μ':=by
  have hcf:=density_to_cf F d hν hc μ hp H
  have hcf':=density_to_cf F d hν hc μ' hp' H'
  obtain ⟨e,_⟩:=target_expansion h P hν hc
  have Heq:=contribution_target h hc μ hcf
  have Heq':=contribution_target h hc μ' hcf'
  exact unique_mix _ μ μ' _ hp hp'
    (contribution_integrable h hc μ hcf _) (contribution_integrable h hc μ' hcf' _)
    (e.congr Heq.symm) (Heq.trans Heq'.symm)

end StudentMix
