import Shift
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Katona
open Set MeasureTheory
open scoped ENNReal
/-- Löh, Ergodic Theory of Groups, Prop. 1.2.43(3), on the enumerated fair Bernoulli shift. -/
def FreeInput : Prop := ∀ r, pi (free r) = 1
/-- Bekka, Spectral rigidity, §§4.2–4.3: indicator mixing, obtained by subtracting constants
in L² and applying the centered adjacency norm. -/
def MixInput : Prop := ∀ r (A B : Set Ω), MeasurableSet A → MeasurableSet B →
    (∑ s : Gen r, pi (A ∩ (shift r (gen r s)) ⁻¹' B)) ≤
      (Fintype.card (Gen r) : ℝ≥0∞) * pi A * pi B +
      2 * ENNReal.ofReal (Real.sqrt ((Fintype.card (Gen r) : ℝ)-1)) *
        (pi A * pi B)^((1/2):ℝ)
theorem chooseBlock (H : FreeInput) (r : ℕ) :
    ∃ K : Set Ω, K ⊆ free r ∧ IsCompact K ∧ (3/4:ℝ≥0∞) < pi K := by
  apply (free_meas r).exists_lt_isCompact_of_ne_top (measure_ne_top _ _)
  rw [H r]; exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))).mpr (by norm_num)
def localRel (r : ℕ) (K : Set Ω) : Set (Ω × Ω) :=
  {z | z.1 ∈ K ∧ z.2 ∈ K ∧ ∃ s : Gen r, shift r (gen r s) z.1 = z.2}
theorem local_compact r K (hk : IsCompact K) : IsCompact (localRel r K) := by
  have H (s : Gen r) : IsClosed {z : Ω × Ω | shift r (gen r s) z.1 = z.2} :=
    isClosed_eq ((shift_cont _ _).comp continuous_fst) continuous_snd
  rw [show localRel r K = ⋃ s : Gen r, (K ×ˢ K) ∩ {z | shift r (gen r s) z.1 = z.2} by
    ext z; simp [localRel,and_assoc,exists_and_left]]
  exact isCompact_iUnion (fun s => (hk.prod hk).inter_right (H s))
theorem local_symm r K {x y : Ω} (h : (x,y) ∈ localRel r K) :
    (y,x) ∈ localRel r K := by
  obtain ⟨hx,hy,s,hs⟩ := h
  refine ⟨hy,hx,(s.1,!s.2),?_⟩
  change shift r (gen r s) x = y at hs
  change shift r (gen r (s.1,!s.2)) y = x
  rw [← gen_inv,← hs,shift_inv]
variable {X : Type} [MeasurableSpace X]
noncomputable def edgeTerm (r : ℕ) (K : Set Ω) (F : Ω → X) (s : Gen r) :
    Measure (X × X) :=
  ((pi.restrict (K ∩ (shift r (gen r s)) ⁻¹' K)).map
    (fun x => (F x,F (shift r (gen r s) x))))
noncomputable def witness (r : ℕ) (K : Set Ω) (F : Ω → X) : Measure (X × X) :=
  ∑ s : Gen r, edgeTerm r K F s
theorem term_mass {r K F s} (hK : MeasurableSet K) (hF : Measurable F) :
    edgeTerm (X:=X) r K F s univ = pi (K ∩ (shift r (gen r s)) ⁻¹' K) := by
  have hm : Measurable (fun x => (F x,F (shift r (gen r s) x))) := hF.prodMk (hF.comp (shift_cont _ _).measurable)
  rw [edgeTerm,Measure.map_apply hm MeasurableSet.univ]
  simp
theorem measure_overlap {r g K} (hK : MeasurableSet K) (hq : (3/4:ℝ≥0∞) ≤ pi K) :
    1/2 ≤ pi (K ∩ (shift r g) ⁻¹' K) := by
  have hm := (shift_mp r g).measure_preimage hK.nullMeasurableSet
  have hu := measure_union_add_inter (μ:=pi) K ((shift_cont _ g).measurable hK)
  rw [hm] at hu
  have h1 : pi (K ∪ (shift r g) ⁻¹' K) ≤ 1 := prob_le_one
  have H : (3/4:ℝ≥0∞)+(3/4:ℝ≥0∞) ≤ 1+pi (K ∩ (shift r g) ⁻¹' K) :=
    (add_le_add hq hq).trans (hu.symm.le.trans (add_le_add h1 le_rfl))
  have h2 : (1:ℝ≥0∞)+1/2 ≤ 1+pi (K ∩ (shift r g) ⁻¹' K) := by
    have hn : (3/4:ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have E : (1:ℝ≥0∞)+1/2 = 3/4+3/4 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by simp) (ENNReal.add_ne_top.mpr ⟨hn,hn⟩)).mp
      rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add hn hn]
      norm_num
    rw [E]; exact H
  exact ENNReal.le_of_add_le_add_left ENNReal.one_ne_top h2
theorem witness_mass {r K F} (hK : MeasurableSet K) (hF : Measurable F)
    (hq : (3/4:ℝ≥0∞) ≤ pi K) :
    (Fintype.card (Gen r) : ℝ≥0∞)/2 ≤ witness (X:=X) r K F univ := by
  rw [witness,Measure.finsetSum_apply]
  calc
    _ = ∑ _s : Gen r, (1/2:ℝ≥0∞) := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun s _ => by rw [term_mass hK hF]; exact measure_overlap hK hq
theorem witness_support {r K F} {E : Set (X × X)} (hF : Measurable F) (hE : MeasurableSet E)
    (h : ∀ x y, (x,y) ∈ localRel r K → (F x,F y) ∈ E) :
    witness (X:=X) r K F E = witness r K F univ := by
  rw [witness,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro s _
  have hm : Measurable (fun x => (F x,F (shift r (gen r s) x))) := hF.prodMk (hF.comp (shift_cont _ _).measurable)
  rw [edgeTerm,Measure.map_apply hm hE,
    Measure.map_apply hm MeasurableSet.univ,
    Measure.restrict_apply (hm hE),
    preimage_univ, Measure.restrict_apply MeasurableSet.univ,univ_inter]
  congr 1
  apply inter_eq_right.mpr
  intro x hx
  exact h _ _ ⟨hx.1,hx.2,s,rfl⟩
theorem witness_square (H : MixInput) {r K F} (hK : MeasurableSet K) (hF : Measurable F)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    witness (X:=X) r K F (A ×ˢ B) ≤
      (Fintype.card (Gen r) : ℝ≥0∞) * pi (K ∩ F ⁻¹' A) * pi (K ∩ F ⁻¹' B) +
      2 * ENNReal.ofReal (Real.sqrt ((Fintype.card (Gen r) : ℝ)-1)) *
       (pi (K ∩ F ⁻¹' A) * pi (K ∩ F ⁻¹' B))^((1/2):ℝ) := by
  refine le_trans ?_ (H r _ _ (hK.inter (hF hA)) (hK.inter (hF hB)))
  rw [witness,Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro s _
  have hm : Measurable (fun x => (F x,F (shift r (gen r s) x))) := hF.prodMk (hF.comp (shift_cont _ _).measurable)
  rw [edgeTerm,Measure.map_apply hm (hA.prod hB),
    Measure.restrict_apply (hm (hA.prod hB))]
  apply measure_mono
  intro x hx
  exact ⟨⟨hx.2.1,hx.1.1⟩,hx.2.2,hx.1.2⟩
end Katona
