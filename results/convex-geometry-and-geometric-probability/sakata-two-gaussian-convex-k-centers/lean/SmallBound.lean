import Profile
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

lemma integral_I_const (c:ℝ) : (∫ _t in I,c)=c := by
  rw [setIntegral_const,Measure.real,Real.volume_Icc]
  norm_num
lemma G_shift_I_le {ρ:ℝ} (hρ:0<ρ) (s:ℝ) : (∫ t in I,G ρ (s-t))≤mass ρ := by
  rw [← G_shift_full s]
  exact setIntegral_le_integral (G_shift_integrable hρ s) (ae_of_all _ fun t=>(G_pos _ _).le)

lemma S_upper (k:ℕ) {s e:ℝ} (hs:s∈I) (he:0<e) :
  S k s≤f s+e/4+G (δ k) e/mass (δ k) := by
  have hfs:=f_bounds hs
  have hpos:0≤f s+e/4 := by linarith [hfs.1]
  have hd:=δ_pos k
  have H (t:ℝ) (ht:t∈I) : G (δ k) (s-t)*A (δ k) (h k) t*B (δ k) (η k) t ≤
      (f s+e/4)*G (δ k) (s-t)+G (δ k) e := by
    have hA:=A_bounds (w:=h k) (t:=t) hd
    have hB:=B_bounds (ρ:=δ k) (η_pos k) ht
    have hf:=f_bounds ht
    have hab: A (δ k) (h k) t*B (δ k) (η k) t≤f t :=
      (mul_le_mul hA.2 hB.2.1 hB.1 zero_le_one).trans_eq (one_mul _)
    have hp : G (δ k) (s-t)*A (δ k) (h k) t*B (δ k) (η k) t≤G (δ k) (s-t)*f t := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hab (G_pos _ _).le
    by_cases hnear:|s-t|≤e
    · have hft:f t≤f s+e/4 := by unfold f; linarith [(abs_le.mp hnear).2]
      calc
        _≤G (δ k) (s-t)*f t := hp
        _≤(f s+e/4)*G (δ k) (s-t) := by rw [mul_comm (f s+e/4)]; exact mul_le_mul_of_nonneg_left hft (G_pos _ _).le
        _≤_ := le_add_of_nonneg_right (G_pos _ _).le
    · have hg:G (δ k) (s-t)≤G (δ k) e := G_anti (by rw [abs_of_pos he]; exact le_of_not_ge hnear)
      calc
        _≤G (δ k) (s-t)*f t := hp
        _≤G (δ k) e := (mul_le_mul hg hf.2 (by linarith [hf.1]) (G_pos _ _).le).trans_eq (mul_one _)
        _≤_ := le_add_of_nonneg_left (mul_nonneg hpos (G_pos _ _).le)
  have hGint := (G_shift_integrable hd s).integrableOn (s:=I)
  have hi := (hGint.const_mul (f s+e/4)).add (integrableOn_const (C:=G (δ k) e) isCompact_Icc.measure_lt_top.ne)
  have hh:=setIntegral_mono_on (S_int k s) hi measurableSet_Icc H
  simp only [Pi.add_apply] at hh
  rw [integral_add (hGint.const_mul _) (integrableOn_const isCompact_Icc.measure_lt_top.ne),integral_const_mul,integral_I_const] at hh
  have hb:=mul_le_mul_of_nonneg_left (G_shift_I_le hd s) hpos
  unfold S
  apply (div_le_iff₀ (mass_pos hd)).2
  calc
    _≤(f s+e/4)*(∫ t in I,G (δ k) (s-t))+G (δ k) e := hh
    _≤(f s+e/4)*mass (δ k)+G (δ k) e := add_le_add hb le_rfl
    _=(f s+e/4+G (δ k) e/mass (δ k))*mass (δ k) := by field_simp [(mass_pos hd).ne'] <;> ring

def Ry (k:ℕ) (a:ℝ) : ℝ := massInterval (δ k) (h k*a/2)/mass (δ k)
def Rt (k:ℕ) (e:ℝ) : ℝ := massInterval (δ k) e/mass (δ k)
def P (k:ℕ) (a e:ℝ) : ℝ := G (δ k) (η k)*Ry k a*Rt k e
lemma P_bounds (k:ℕ) (a e:ℝ) : 0≤P k a e ∧ P k a e≤1 := by
  have h1:=A_bounds (w:=h k) (t:=a/2) (δ_pos k)
  have h2:0≤Ry k a ∧ Ry k a≤1 := by unfold Ry; exact ⟨div_nonneg (mi_nonneg _ _) (mass_pos (δ_pos k)).le,(div_le_one (mass_pos (δ_pos k))).mpr (mi_le_mass (δ_pos k) _)⟩
  have h3:0≤Rt k e ∧ Rt k e≤1 := by unfold Rt; exact ⟨div_nonneg (mi_nonneg _ _) (mass_pos (δ_pos k)).le,(div_le_one (mass_pos (δ_pos k))).mpr (mi_le_mass (δ_pos k) _)⟩
  unfold P
  refine ⟨mul_nonneg (mul_nonneg (G_pos _ _).le h2.1) h3.1,?_⟩
  calc
    _≤1*1*1 := mul_le_mul (mul_le_mul (G_le _ _) h2.2 h2.1 zero_le_one) h3.2 h3.1 (by norm_num)
    _=1 := by norm_num

lemma S_lower (k:ℕ) {a b s e:ℝ} (ha:0<a) (hb:b<1) (hs:s∈Icc a b)
    (he:0<e) (hea:e≤a/2) (heb:e≤1-b) : (f s-e/4)*P k a e≤S k s := by
  have hsI:s∈I := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have he1:e≤1 := by linarith [hs.1,hs.2]
  have hp0:0≤f s-e/4 := by linarith [(f_bounds hsI).1]
  let U:=Icc (s-e) (s+e)
  have hU:U⊆I := fun t ht=>⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
  have hd:=δ_pos k
  have hr0:0≤Ry k a := div_nonneg (mi_nonneg _ _) (mass_pos hd).le
  let c:ℝ:=(f s-e/4)*G (δ k) (η k)*Ry k a
  have hpoint (t:ℝ) (ht: t∈U) : G (δ k) (s-t)*c ≤ G (δ k) (s-t)*A (δ k) (h k) t*B (δ k) (η k) t := by
    have htI:=hU ht
    have htlow:a/2≤t := by linarith [ht.1,hs.1]
    have htB:=B_bounds (ρ:=δ k) (η_pos k) htI
    have htA:=A_bounds (w:=h k) (t:=t) hd
    have hr : Ry k a≤A (δ k) (h k) t := by
      unfold Ry A
      apply div_le_div_of_nonneg_right _ (mass_pos hd).le
      apply mi_mono
      have H:=mul_le_mul_of_nonneg_left htlow (h_pos k).le
      linarith
    have hf: f s-e/4≤f t := by unfold f; linarith [ht.2]
    have hB : (f s-e/4)*G (δ k) (η k)≤B (δ k) (η k) t :=
      (mul_le_mul_of_nonneg_right hf (G_pos _ _).le).trans htB.2.2
    have H := mul_le_mul hB hr hr0 htB.1
    have H' := mul_le_mul_of_nonneg_left H (G_pos (δ k) (s-t)).le
    unfold c
    simpa only [mul_assoc,mul_left_comm,mul_comm] using H'
  have hGint := (G_shift_integrable hd s).integrableOn (s:=U)
  have hSI := S_int k s
  have hu := setIntegral_mono_on (hGint.mul_const c) (hSI.mono_set hU) measurableSet_Icc hpoint
  rw [integral_mul_const,mass_shift (δ k) s e he.le] at hu
  have hpInt := setIntegral_mono_set hSI (ae_of_all _ fun t=>by
    exact mul_nonneg (mul_nonneg (G_pos _ _).le (A_bounds (w:=h k) (t:=t) hd).1)
      (div_nonneg (mi_nonneg _ _) (by have :=η_pos k; positivity))) (Eventually.of_forall hU)
  unfold S
  apply (le_div_iff₀ (mass_pos hd)).2
  calc
    (f s-e/4)*P k a e*mass (δ k) = massInterval (δ k) e*c := by unfold P Rt c; field_simp [(mass_pos hd).ne'] <;> ring
    _≤_ := hu.trans hpInt
end
end Sakata
