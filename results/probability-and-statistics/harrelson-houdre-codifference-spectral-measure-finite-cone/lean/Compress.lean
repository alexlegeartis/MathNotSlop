import Ray
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

def e0 (m : ℕ) : Vec m := fun k => if k=0 then 1 else 0

theorem mass_e0 (m : ℕ) : mass (e0 m)=1 := by
  unfold mass
  simp [e0,apply_ite Complex.normSq]

theorem real_e0 (m : ℕ) : RealVec (e0 m) := by
  intro k; unfold e0; split_ifs <;> simp

theorem e0_mem (m : ℕ) : e0 m∈UnitSet m :=
  Or.inl ⟨mass_e0 m,real_e0 m⟩

theorem dat_e0 (m : ℕ) : dat (e0 m)=0 := by
  ext h
  change lag (e0 m) (h.val+1)=0
  unfold lag
  apply Finset.sum_eq_zero
  intro k hk
  split_ifs with hh
  · by_cases he : k=0
    · subst k
      have hn : (⟨(0:Fin (m+1)).val+h.val+1,by simpa [Nat.add_assoc] using hh⟩ : Fin (m+1)) ≠ 0 := by
        intro he
        have := congrArg Fin.val he
        simp at this
      have hn' : (⟨(0:Fin (m+1)).val+(h.val+1),hh⟩ : Fin (m+1)) ≠ 0 := by
        intro he
        have H := congrArg Fin.val he
        simp at H
      simp [e0,hn']
    · simp [e0,he]
  · rfl

theorem zero_mem_K (m : ℕ) : (0 : Data m)∈K m :=
  ⟨e0 m,e0_mem m,dat_e0 m⟩

def normalized {m : ℕ} (u : Vec m) : Data m :=
  (mass u)⁻¹ • dat u

theorem normalized_mem {m : ℕ} {u : Vec m} (hu : RealVec u ∨ Circ u) :
    normalized u ∈ K m := by
  by_cases hn : u=0
  · subst u
    simpa [normalized,mass] using zero_mem_K m
  · let s := Real.sqrt (mass u)
    let v : Vec m := s⁻¹ • u
    have H : v∈UnitSet m ∧ u=s • v := by
      rcases hu with hr|hc
      · obtain ⟨hr',he⟩ := normalize_real hr hn
        exact ⟨Or.inl hr',he⟩
      · obtain ⟨hc',he⟩ := normalize_circ hc hn
        exact ⟨Or.inr hc',he⟩
    refine ⟨v,H.1,?_⟩
    have he : s^2=mass u := Real.sq_sqrt (mass_nonneg _)
    have hpos := mass_pos hn
    unfold normalized
    rw [show dat v=(s⁻¹)^2 • dat u from dat_smul _ _,inv_pow,he]

theorem recover_dat {m : ℕ} (u : Vec m) : mass u • normalized u=dat u := by
  by_cases h : mass u=0
  · have hu := (mass_eq_zero u).mp h
    subst u
    simp [normalized,mass]
    ext i
    simp [dat,lag]
  · rw [normalized,smul_smul,mul_inv_cancel₀ h,one_smul]

theorem measurable_normalized {m : ℕ} : Measurable (normalized : Vec m → Data m) := by
  unfold normalized
  exact continuous_mass.measurable.inv.smul continuous_dat.measurable

def FiniteCone {m : ℕ} (B : ℝ) (c : Data m) : Prop :=
  ∃ (t : Fin (2*m+1) → ℝ) (v : Fin (2*m+1) → Vec m),
    (∀ i, 0≤t i) ∧ (∀ i, RealVec (v i) ∨ Circ (v i)) ∧
    B = ∑ i, t i * mass (v i) ∧ c = ∑ i, t i • dat (v i)

theorem finite_zero (m : ℕ) : FiniteCone (m:=m) 0 0 := by
  refine ⟨fun _ => 0,fun _ => e0 m,fun _ => le_rfl,fun _ => Or.inl (real_e0 m),?_,?_⟩ <;> simp

theorem from_hull {m : ℕ} {B : ℝ} (hB : 0≤B) {y : Data m} (hy : y ∈ convexHull ℝ (K m)) :
    FiniteCone B (B • y) := by
  classical
  obtain ⟨z,w,hz,hw,hone,hy'⟩ := Compression.pad hy 0 (zero_mem_K m)
  choose u hu hdu using hz
  choose v hv a ha hm hd hpoly using fun i => unit_actual (hu i)
  refine ⟨fun i => B*w i*a i,v,fun i => mul_nonneg (mul_nonneg hB (hw i)) (ha i),hv,?_,?_⟩
  · simp_rw [mul_assoc,hm,mul_one,←Finset.mul_sum,hone,mul_one]
  · calc
      B • y = B • ∑ i, w i • z i := by rw [hy']
      _ = ∑ i, (B*w i*a i) • dat (v i) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        calc
          B • (w i • z i) = B • (w i • (a i • dat (v i))) := by rw [hd i,hdu i]
          _ = (B*w i*a i) • dat (v i) := by rw [smul_smul,smul_smul,mul_assoc]

theorem integral_rays {m : ℕ} {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {w : α → Vec m} (hw : Measurable w) (hm : Integrable (fun x => mass (w x)) ν)
    (hc : ∀ x, RealVec (w x) ∨ Circ (w x)) :
    ∃ y∈convexHull ℝ (K m),
      (∫ x, dat (w x) ∂ν) = (∫ x, mass (w x) ∂ν) • y := by
  have H := Compression.ray (compact_K m) ⟨0,zero_mem_K m⟩
    (continuous_mass.measurable.comp hw) hm (fun x => mass_nonneg (w x))
    (measurable_normalized.comp hw) (fun x => normalized_mem (hc x))
  simpa only [Function.comp_apply,recover_dat] using H

theorem compress {m g : ℕ} (a : Fin g → Vec m) (ha : ∀ i, RealVec (a i) ∨ Circ (a i))
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {w : α → Vec m}
    (hw : Measurable w) (hm : Integrable (fun x => mass (w x)) ν)
    (hc : ∀ x, RealVec (w x) ∨ Circ (w x)) :
    FiniteCone ((∑ i, mass (a i)) + ∫ x, mass (w x) ∂ν)
      ((∑ i, dat (a i)) + ∫ x, dat (w x) ∂ν) := by
  obtain ⟨y,hy,he⟩ := integral_rays hw hm hc
  let b : Unit ⊕ Fin g → ℝ
    | .inl _ => ∫ x, mass (w x) ∂ν
    | .inr i => mass (a i)
  let d : Unit ⊕ Fin g → Data m
    | .inl _ => y
    | .inr i => normalized (a i)
  have hb (i) : 0≤b i := by
    rcases i with _|i
    · exact integral_nonneg fun x => mass_nonneg (w x)
    · exact mass_nonneg (a i)
  have hd (i) : d i ∈ convexHull ℝ (K m) := by
    rcases i with _|i
    · exact hy
    · exact subset_convexHull ℝ (K m) (normalized_mem (ha i))
  have hB : ∑ i,b i=(∑ i, mass (a i)) + ∫ x, mass (w x) ∂ν := by
    simp [b,Fintype.sum_sum_type,add_comm]
  have hD : ∑ i,b i • d i=(∑ i, dat (a i)) + ∫ x, dat (w x) ∂ν := by
    simp [b,d,Fintype.sum_sum_type,recover_dat,he,add_comm]
  rw [←hB,←hD]
  let B := ∑ i,b i
  have hB0 : 0≤B := Finset.sum_nonneg fun i _ => hb i
  by_cases hz : B=0
  · have hbz (i) : b i=0 := by
      apply le_antisymm _ (hb i)
      have h := Finset.single_le_sum (f:=b) (fun j _ => hb j) (Finset.mem_univ i)
      exact h.trans_eq hz
    change FiniteCone B (∑ i,b i • d i)
    simp_rw [hz,hbz,zero_smul,Finset.sum_const_zero]
    exact finite_zero m
  · have hBp : 0<B := lt_of_le_of_ne hB0 (Ne.symm hz)
    have hones : ∑ i,B⁻¹*b i=1 := by
      rw [←Finset.mul_sum,show ∑ i,b i=B from rfl,inv_mul_cancel₀ hz]
    have hmem : ∑ i,(B⁻¹*b i) • d i ∈ convexHull ℝ (K m) :=
      (convex_convexHull ℝ (K m)).sum_mem (t:=Finset.univ)
        (fun i _ => mul_nonneg (inv_nonneg.mpr hB0) (hb i)) hones (fun i _ => hd i)
    have hf := from_hull hB0 hmem
    rw [Finset.smul_sum] at hf
    have heq : ∑ i,B • ((B⁻¹*b i) • d i) = ∑ i,b i • d i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_smul,←mul_assoc,mul_inv_cancel₀ hz,one_mul]
    rw [heq] at hf
    exact hf

end
end Codiff
