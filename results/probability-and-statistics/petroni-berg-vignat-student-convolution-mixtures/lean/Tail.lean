import Density
noncomputable section
open Real Set Filter Topology MeasureTheory Finset
namespace StudentMix

lemma shifted_tail {f:ℝ→ℝ} {a b C:ℝ}
    (h:Tendsto (fun r:ℝ=>r^a*f r) atTop (𝓝 C)) (hab:b<a):
    Tendsto (fun r:ℝ=>r^b*f r) atTop (𝓝 0):=by
  have H:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  have H':Tendsto (fun r:ℝ=>r^(b-a)) atTop (𝓝 0):=by
    convert H using 1 <;> ring_nf
  have hh:=H'.mul h
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change r^(b-a)*(r^a*f r)=r^b*f r
  rw [←mul_assoc,←Real.rpow_add hr]
  congr 2; ring

lemma unique_tail_exponent {f:ℝ→ℝ} {a b A B:ℝ}
    (ha:Tendsto (fun r:ℝ=>r^a*f r) atTop (𝓝 A))
    (hb:Tendsto (fun r:ℝ=>r^b*f r) atTop (𝓝 B))
    (hA:0<A) (hB:0<B):a=b:=by
  rcases lt_trichotomy a b with h|h|h
  · have H:=tendsto_nhds_unique ha (shifted_tail hb h)
    linarith
  · exact h
  · have H:=tendsto_nhds_unique hb (shifted_tail ha h)
    linarith

lemma scaled_tail_identity (d:ℕ) {ν c r:ℝ} (hν:0<ν) (hc:0<c) (hr:0<r):
    r^(2*ν+dim d)*scaledDensity d ν c (axis d r)=
      c^(-dim d)*Acoef d ν*(c^2/(1+(c/r)^2))^(ν+dim d/2):=by
  unfold scaledDensity
  rw [axis_norm,abs_of_pos hr,max_eq_left hν.le]
  have hbase:0<1+(r/c)^2:=by positivity
  have he:2*ν+dim d=2*(ν+dim d/2):=by ring
  rw [he,Real.rpow_mul hr.le,Real.rpow_two,Real.rpow_neg hbase.le]
  have Hratio:r^2/(1+(r/c)^2)=c^2/(1+(c/r)^2):=by
    field_simp [hc.ne',hr.ne']; ring
  rw [←Hratio,Real.div_rpow (by positivity) hbase.le]
  ring

lemma scaled_tail (d:ℕ) {ν c:ℝ} (hν:0<ν) (hc:0<c):
    Tendsto (fun r:ℝ=>r^(2*ν+dim d)*scaledDensity d ν c (axis d r)) atTop
      (𝓝 (c^(2*ν)*Acoef d ν)):=by
  have h0:Tendsto (fun r:ℝ=>c/r) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c
  have h1:Tendsto (fun r:ℝ=>1+(c/r)^2) atTop (𝓝 1):=by
    simpa using (h0.pow 2).const_add (1:ℝ)
  have h2:Tendsto (fun r:ℝ=>c^2/(1+(c/r)^2)) atTop (𝓝 (c^2)):=by
    have HH:= (tendsto_const_nhds (x:=c^2)).div h1 one_ne_zero
    rw [div_one] at HH
    exact HH.congr' (Eventually.of_forall (fun r=>rfl))
  have h3:Tendsto (fun r:ℝ=>(c^2/(1+(c/r)^2))^(ν+dim d/2)) atTop
      (𝓝 ((c^2)^(ν+dim d/2))):=
    (Real.continuousAt_rpow_const _ _ (Or.inl (pow_ne_zero _ hc.ne'))).tendsto.comp h2
  have h4:=h3.const_mul (c^(-dim d)*Acoef d ν)
  have Hcoeff:c^(-dim d)*Acoef d ν*(c^2)^(ν+dim d/2)=c^(2*ν)*Acoef d ν:=by
    rw [←Real.rpow_two,←Real.rpow_mul hc.le]
    calc _=(c^(-dim d)*c^(2*(ν+dim d/2)))*Acoef d ν:=by ring
      _=_:=by rw [←Real.rpow_add hc]; congr 2; ring
  rw [Hcoeff] at h4
  apply h4.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (scaled_tail_identity d hν hc hr).symm

def massAt (μ:Measure ℝ) (L:ℝ) (j:ℕ):ℝ := μ.real {L-(j:ℝ)}
lemma massAt_nonneg (μ:Measure ℝ) (L:ℝ) (j:ℕ):0≤massAt μ L j:=measureReal_nonneg
lemma massAt_pos_order (μ:Measure ℝ) [IsFiniteMeasure μ]
    {L:ℝ} {j:ℕ} (hp:∀ᵐ x ∂μ,0<x) (hj:0<massAt μ L j):0<L-j:=by
  by_contra H
  have hz:=ae_iff.mp hp
  have hz':μ {L-(j:ℝ)}=0:=measure_mono_null (by
    rintro x (rfl: x=L-(j:ℝ)); exact H) hz
  have hs:massAt μ L j=0:=by unfold massAt; rw [measureReal_def,hz',ENNReal.toReal_zero]
  linarith

lemma mass_sum_one (μ:Measure ℝ) [IsProbabilityMeasure μ] {L:ℝ} {N:ℕ}
    (hg:∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=L-j):∑ j∈range N,massAt μ L j=1:=by
  have H:=GridIntegral.integrate hg (fun _=> (1:ℝ))
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one] at H
  exact H.symm

lemma maximum_mass_index (μ:Measure ℝ) [IsProbabilityMeasure μ] {L:ℝ} {N:ℕ}
    (hg:∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=L-j):
    ∃ J:ℕ,J<N∧0<massAt μ L J∧∀ j:ℕ,j<N→0<massAt μ L j→j≤J:=by
  let S:Finset ℕ:=(range N).filter (fun j=>0<massAt μ L j)
  have hS:S.Nonempty:=by
    by_contra H
    have Hzero:∑ j∈range N,massAt μ L j=0:=by
      apply sum_eq_zero
      intro j hj
      have hh:¬0<massAt μ L j:=fun h=>H ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
      exact le_antisymm (le_of_not_gt hh) (massAt_nonneg μ L j)
    linarith [mass_sum_one μ hg]
  let J:=S.max' hS
  have HJ:=mem_filter.mp (max'_mem S hS)
  refine ⟨J,mem_range.mp HJ.1,HJ.2,?_⟩
  intro j hj hpos
  exact le_max' S j (mem_filter.mpr ⟨mem_range.mpr hj,hpos⟩)

lemma finite_tail_at_min (d:ℕ) {c L:ℝ} (hc:0<c) (μ:Measure ℝ)
    [IsProbabilityMeasure μ] {N J:ℕ} (hp:∀ᵐ x ∂μ,0<x)
    (hg:∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=L-j)
    (hJ:J<N) (hm:0<massAt μ L J)
    (hmax:∀ j:ℕ,j<N→0<massAt μ L j→j≤J):
    Tendsto (fun r:ℝ=>r^(2*(L-J)+dim d)*(∫ s,scaledDensity d s c (axis d r) ∂μ)) atTop
      (𝓝 (massAt μ L J*(c^(2*(L-J))*Acoef d (L-J)))):=by
  let v:=L-(J:ℝ)
  have hv:0<v:=massAt_pos_order μ hp hm
  let f:ℕ→ℝ→ℝ:=fun j r=>massAt μ L j*(r^(2*v+dim d)*scaledDensity d (L-j) c (axis d r))
  let C:=massAt μ L J*(c^(2*v)*Acoef d v)
  have Hterm:∀ j∈range N,Tendsto (f j) atTop (𝓝 (if j=J then C else 0)):=by
    intro j hj
    by_cases hjeq:j=J
    · subst j
      simp only [f,if_pos rfl,C]
      exact (scaled_tail d hv hc).const_mul _
    · rw [if_neg hjeq]
      by_cases hjp:0<massAt μ L j
      · have hjlt:j<J:=lt_of_le_of_ne (hmax j (mem_range.mp hj) hjp) hjeq
        have hcast:(j:ℝ)<J:=by exact_mod_cast hjlt
        have hn:0<L-(j:ℝ):=massAt_pos_order μ hp hjp
        have Hexp:2*v+dim d<2*(L-(j:ℝ))+dim d:=by unfold v; linarith
        have H:=shifted_tail (scaled_tail d hn hc) Hexp
        simpa [f,mul_zero] using H.const_mul (massAt μ L j)
      · have Hzero:massAt μ L j=0:=le_antisymm (le_of_not_gt hjp) (massAt_nonneg μ L j)
        simp [f,Hzero]
  have HS:=tendsto_finset_sum (range N) Hterm
  have Hcoeff:∑ j∈range N,(if j=J then C else 0)=C:=by
    simp [hJ]
  rw [Hcoeff] at HS
  apply HS.congr'
  apply Eventually.of_forall
  intro r
  change (∑ j∈range N,massAt μ L j*(r^(2*v+dim d)*scaledDensity d (L-j) c (axis d r)))=
    r^(2*v+dim d)*(∫ s,scaledDensity d s c (axis d r) ∂μ)
  rw [GridIntegral.integrate hg,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  unfold massAt
  ring

-- The grid's smallest charged order equals the original order by the
-- exact positive tail theorem, not by an unjustified interchange of limits.
theorem align_grid (T:TailPrior) (d:ℕ) {ν c L:ℝ} (hν:0<ν) (hc:0<c)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] (hp:∀ᵐ x ∂μ,0<x)
    (H:DensityEquation d ν c μ) {N:ℕ}
    (hg:∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=L-j):
    ∃ J:ℕ,J<N∧L=ν+J∧0<μ.real {ν}∧
      (∀ j:ℕ,j<N→0<massAt μ L j→j≤J)∧
      (∀ᵐ x ∂μ,∃ j:ℕ,j≤J∧x=ν+j):=by
  obtain ⟨J,hJ,hpJ,hmax⟩:=maximum_mass_index μ hg
  have hv:0<L-(J:ℝ):=massAt_pos_order μ hp hpJ
  have Htail:=finite_tail_at_min d hc μ hp hg hJ hpJ hmax
  have H1: Tendsto (fun r:ℝ=>r^(2*(L-(J:ℝ))+dim d)*powerDensity d ν c (axis d r)) atTop
      (𝓝 (massAt μ L J*(c^(2*(L-(J:ℝ)))*Acoef d (L-J)))):=by
    apply Htail.congr'
    exact Eventually.of_forall fun r=>by
      change r^(2*(L-(J:ℝ))+dim d)*(∫ s,scaledDensity d s c (axis d r) ∂μ)=_
      rw [(H (axis d r)).2]
  have hpp:0<massAt μ L J*(c^(2*(L-(J:ℝ)))*Acoef d (L-J)):=
    mul_pos hpJ (mul_pos (Real.rpow_pos_of_pos hc _) (Acoef_pos d hv))
  have he:=unique_tail_exponent H1 (T d ν c hν hc) hpp (mul_pos hc (Acoef_pos d hν))
  have heq:L=ν+J:=by linarith
  have Hbottom:0<μ.real {ν}:=by
    have hh:L-(J:ℝ)=ν:=by linarith
    simpa [massAt,hh] using hpJ
  refine ⟨J,hJ,heq,Hbottom,hmax,?_⟩
  have hcharge:∀ᵐ x ∂μ,∀ j:ℕ,massAt μ L j=0→x≠L-j:=by
    rw [ae_all_iff]
    intro j
    by_cases H0:massAt μ L j=0
    · have hzero:μ {L-(j:ℝ)}=0:=(measureReal_eq_zero_iff (μ:=μ) (s:={L-(j:ℝ)})).mp H0
      have HH:∀ᵐ x ∂μ,x≠L-(j:ℝ):=by
        rw [ae_iff]
        have he:{x:ℝ|¬ x≠L-(j:ℝ)}={L-(j:ℝ)}:=by ext x; simp
        rw [he]; exact hzero
      exact HH.mono (fun _ h _=>h)
    · exact ae_of_all μ (fun _ h=>False.elim (H0 h))
  filter_upwards [hg,hcharge] with x hx hch
  obtain ⟨i,hi,hxi⟩:=hx
  have hm:0<massAt μ L i:=lt_of_le_of_ne (massAt_nonneg μ L i) (Ne.symm (fun h=>hch i h hxi))
  have hle:=hmax i hi hm
  refine ⟨J-i,by omega,?_⟩
  rw [hxi,heq,Nat.cast_sub hle]
  ring

end StudentMix
