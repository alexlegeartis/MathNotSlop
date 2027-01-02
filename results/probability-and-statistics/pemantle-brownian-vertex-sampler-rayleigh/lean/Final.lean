import UniformBridge
import Field
import Det
import Upper
namespace BrownVertex
open Set MeasureTheory Real
variable {Ω : Type*} [MeasurableSpace Ω] {M : BrownianFamily Ω}
variable (H : ExitFacts M) (L : Law)
lemma start_small {e : ℝ} (he : 0 < e) (ht : e ≤ 1/2^160) : hyp (chart (start e)) := by
  have p := start_mem (d:=0) he he (ht.trans_lt (by norm_num)) false
  exact cone_hyp ⟨p.2.2.1.1.le,p.2.2.1.2.le⟩ (ht.trans (by norm_num))
include H in
lemma pair_nonRayleigh (R : Restart (M:=M) L) {e : ℝ} (he : 0 < e) (ht : e ≤ 1/2^160) :
    ∃ t : ℝ, 0 < t ∧
      (L.w (start e) 0*t + L.w (start e) 1) *
        (L.w (start e) 4*t + L.w (start e) 5) -
          L.w (start e) 2 * L.w (start e) 3 * t < 0 := by
  let p := start e
  have hp := start_small he ht
  have nn := L.nonneg p hp
  have nr := L.norm p hp
  simp [Fin.sum_univ_succ] at nr
  have h12 : L.w p 0 ≤ 1 := by linarith [nn 1,nn 2,nn 3,nn 4,nn 5]
  have hq := rare H L R he (ht.trans_lt (by norm_num))
  have hb := sector H L R he (ht.trans (by norm_num))
  rw [g_prod (p:=start e) he.ne'] at hb
  have hrow : L.w p 3 + L.w p 4 = U p - L.w p 5 := L.row hp
  have hcol : L.w p 3 + L.w p 1 = A p - L.w p 5 := L.col hp
  have Htot := L.sumCross hp
  have htot : L.w p 3 + L.w p 4 + L.w p 1 + L.w p 2 = e-2*L.w p 5 := by
    change L.w p 1+L.w p 2+L.w p 3+L.w p 4=e-2*L.w p 5 at Htot
    linarith
  have hq' : L.w p 5 ≤ 20*e^((9:ℝ)/4) := hq
  have hb' : e/60000-50*e^((9:ℝ)/4) ≤ L.w p 3 - U p*A p/e := hb
  have HH := FieldWitness.det_bound (nn 0) h12 (nn 1) (nn 2) (nn 3) (nn 4) (nn 5)
    he ht hrow hcol htot hq' hb'
  exact FieldWitness.pair14 (nn 0) (nn 1) (nn 4) (nn 5) HH
noncomputable def field4 (t : ℝ) : Fin 4 → ℝ := ![1,t,1,1]
noncomputable def reweight (w : Fin 6 → ℝ) (z : Fin 4 → ℝ) (i : Fin 6) : ℝ :=
  w i * ∏ j ∈ pairs i,z j
noncomputable def Z (w : Fin 6 → ℝ) (z : Fin 4 → ℝ) := ∑ i,reweight w z i
noncomputable def tilted (w : Fin 6 → ℝ) (z : Fin 4 → ℝ) (i : Fin 6) :=
  reweight w z i / Z w z
noncomputable def inc (w : Fin 6 → ℝ) (i : Fin 4) := ∑ j : Fin 6, if i ∈ pairs j then w j else 0
noncomputable def joint (w : Fin 6 → ℝ) (i k : Fin 4) := ∑ j : Fin 6, if i ∈ pairs j ∧ k ∈ pairs j then w j else 0
lemma field_pos {t : ℝ} (ht : 0 < t) (i : Fin 4) : 0 < field4 t i := by
  fin_cases i <;> simp [field4,ht]
lemma inc0 (w : Fin 6 → ℝ) : inc w 0 = w 0+w 1+w 2 := by
  simp [inc,Fin.sum_univ_succ,pairs,Fin.ext_iff,add_assoc]
lemma inc3 (w : Fin 6 → ℝ) : inc w 3 = w 2+w 4+w 5 := by
  simp [inc,Fin.sum_univ_succ,pairs,Fin.ext_iff,add_assoc]
lemma joint03 (w : Fin 6 → ℝ) : joint w 0 3 = w 2 := by
  simp [joint,Fin.sum_univ_succ,pairs,Fin.ext_iff,add_assoc]
lemma tilt_cov {w : Fin 6 → ℝ} (hn : ∀ i, 0 ≤ w i) {t : ℝ} (ht : 0 < t)
    (h : (w 0*t+w 1)*(w 4*t+w 5)-w 2*w 3*t < 0) :
    0 < Z w (field4 t) ∧ (∀ i, 0 ≤ tilted w (field4 t) i) ∧
    (∑ i, tilted w (field4 t) i) = 1 ∧
    inc (tilted w (field4 t)) 0 * inc (tilted w (field4 t)) 3 <
      joint (tilted w (field4 t)) 0 3 := by
  have hw : 0 < w 2 := by
    by_contra! h'
    have h0 := le_antisymm h' (hn 2)
    rw [h0] at h
    have H := mul_nonneg (add_nonneg (mul_nonneg (hn 0) ht.le) (hn 1))
      (add_nonneg (mul_nonneg (hn 4) ht.le) (hn 5))
    linarith
  have hz : Z w (field4 t) =
      w 0*t+w 1+w 2+w 3*t+w 4*t+w 5 := by
    simp [Z,reweight,field4,pairs,Fin.sum_univ_succ]
    <;> ring
  have hp : 0 < Z w (field4 t) := by
    rw [hz]; linarith [mul_nonneg (hn 0) ht.le,mul_nonneg (hn 3) ht.le,mul_nonneg (hn 4) ht.le,hn 1,hn 5]
  have ht' : ∀ i, 0 ≤ reweight w (field4 t) i := by
    intro i
    exact mul_nonneg (hn i) (Finset.prod_nonneg (fun j _ => (field_pos ht j).le))
  refine ⟨hp,fun i => div_nonneg (ht' i) hp.le,?_,?_⟩
  · simp only [tilted,← Finset.sum_div,Z]
    exact div_self hp.ne'
  · let z := Z w (field4 t)
    have E : z = w 0*t+w 1+w 2+w 3*t+w 4*t+w 5 := hz
    rw [inc0,inc3,joint03]
    unfold tilted
    have e0 : reweight w (field4 t) 0 = w 0*t := by simp [reweight,field4,pairs]
    have e1 : reweight w (field4 t) 1 = w 1 := by simp [reweight,field4,pairs]
    have e2 : reweight w (field4 t) 2 = w 2 := by simp [reweight,field4,pairs]
    have e4 : reweight w (field4 t) 4 = w 4*t := by simp [reweight,field4,pairs,mul_comm]
    have e5 : reweight w (field4 t) 5 = w 5 := by simp [reweight,field4,pairs]
    rw [e0,e1,e2,e4,e5]
    change (w 0*t/z + w 1/z + w 2/z) * (w 2/z + w 4*t/z + w 5/z) < w 2/z

    have zp : 0<z := hp
    have E' := congrArg (fun v => w 2*v) E
    field_simp
    nlinarith [h,E']
noncomputable def generating (w : Fin 6 → ℝ) (z : Fin 4 → ℂ) : ℂ :=
  ∑ i,(w i:ℂ)*∏ j ∈ pairs i,z j
lemma gen_eval (w : Fin 6 → ℝ) (a b c d : ℂ) :
    generating w ![a,b,c,d] =
      w 0*a*b+w 1*a*c+w 2*a*d+w 3*b*c+w 4*b*d+w 5*c*d := by
  simp [generating,Fin.sum_univ_succ,pairs] <;> ring
lemma nonStable {w : Fin 6 → ℝ} {t : ℝ}
    (h : (w 0*t+w 1)*(w 4*t+w 5)-w 2*w 3*t < 0) :
    ∃ z : Fin 4 → ℂ, (∀ i, 0 < (z i).im) ∧ generating w z=0 := by
  obtain ⟨u,v,z,hu,hv,hz,E⟩ := FieldWitness.complex_witness h
  refine ⟨![Complex.I,u,v,z],?_,?_⟩
  · intro i; fin_cases i <;> simp [hu,hv,hz]
  · rwa [gen_eval]
variable {Ω' : Type*} [MeasurableSpace Ω'] (G : AmbientBM 4 Ω') (S : SamplerFacts G)
include H S in
theorem actual_uniform (R : ChartRestart G M) {e : ℝ} (he : 0 < e) (ht : e ≤ 1/2^160) :
    let w : Fin 6 → ℝ := fun i => mass G four (chart (start e)) (pairs i)
    (∃ z : Fin 4 → ℝ, (∀ i, 0 < z i) ∧ 0 < Z w z ∧
      (∀ j, 0 ≤ tilted w z j) ∧ (∑ j,tilted w z j)=1 ∧
      inc (tilted w z) 0 * inc (tilted w z) 3 < joint (tilted w z) 0 3) ∧
    (∃ z : Fin 4 → ℂ, (∀ i, 0 < (z i).im) ∧ generating w z=0) := by
  obtain ⟨t,ht',h⟩ := pair_nonRayleigh H (law4 G S) (restart4 G S R) he ht
  exact ⟨⟨field4 t,field_pos ht',tilt_cov (fun i => mass_nonneg G four _ (pairs i)) ht' h⟩,nonStable h⟩
end BrownVertex
