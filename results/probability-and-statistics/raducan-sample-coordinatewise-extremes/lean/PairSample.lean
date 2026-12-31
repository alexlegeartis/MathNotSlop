import Sample
import Moments
namespace RRRZ
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
variable (L U : α → α → Prop)
def relRank (R : α → α → Prop) (h : MeasurableSet (relSet R)) : Rank α where
  r x := 1-μ.real (sect R x)
  meas := measurable_const.sub (section_mass_real μ R h)
  nonneg x := sub_nonneg.mpr measureReal_le_one
  leone x := by linarith [show 0 ≤ μ.real (sect R x) from ENNReal.toReal_nonneg]

lemma rel_moment_bound (R : α → α → Prop) (h : MeasurableSet (relSet R))
    (ha : ∀ x y, R x y → ¬ R y x) : MomentBound (relRank μ R h) μ := by
  intro n
  cases n with
  | zero => simp [moment]
  | succ n =>
    have H := win_real μ R h ha n
    have H1 : moment (relRank μ R h) μ (n+1) = (iid μ (n+1)).real (win R (n+1)) := by
      rw [H]
      simp [moment, w, relRank]
    rw [H1]
    exact measureReal_le_one
lemma rel_moment_eq (R : α → α → Prop) (h : MeasurableSet (relSet R))
    (ha : ∀ x y, R x y → ¬ R y x) (n : ℕ) :
    moment (relRank μ R h) μ (n+1) = (iid μ (n+1)).real (win R (n+1)) := by
  rw [win_real μ R h ha n]
  simp [moment, w, relRank]

def cross : Set (α × α) := {z | L z.2 z.1 ∧ U z.1 z.2}
def jointsect (z : α × α) : Set α := sect L z.1 ∩ sect U z.2
def areal (z : α × α) := μ.real (jointsect L U z)
def doubleTag (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)) : Set (Fin (n+2) → α) :=
  tag L (n+2) i ∩ tag U (n+2) (i.succAbove j)
lemma double_meas (hL : MeasurableSet (relSet L)) (hU : MeasurableSet (relSet U))
    (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)) : MeasurableSet (doubleTag L U n i j) :=
  (tag_meas L hL _ _).inter (tag_meas U hU _ _)
lemma double_disj (hLa : ∀ x y, L x y → ¬ L y x) (hUa : ∀ x y, U x y → ¬ U y x) (n : ℕ) :
    Pairwise (Disjoint on (fun k : Fin (n+2) × Fin (n+1) => doubleTag L U n k.1 k.2)) := by
  intro a b hab
  change Disjoint (doubleTag L U n a.1 a.2) (doubleTag L U n b.1 b.2)
  rw [Set.disjoint_left]
  intro z ha hb
  by_cases h : a.1=b.1
  · have hj : a.2 ≠ b.2 := by
      intro h'
      exact hab (Prod.ext h h')
    have hj' : a.1.succAbove a.2 ≠ b.1.succAbove b.2 := by
      rw [← h]
      exact fun He => hj (Fin.succAbove_right_inj.mp He)
    exact Set.disjoint_left.mp (tag_pairwise U hUa _ hj') ha.2 hb.2
  · exact Set.disjoint_left.mp (tag_pairwise L hLa _ h) ha.1 hb.1

lemma cross_meas (hL : MeasurableSet (relSet L)) (hU : MeasurableSet (relSet U)) :
    MeasurableSet (cross L U) := (hL.preimage measurable_swap).inter hU
lemma joint_meas (hL : MeasurableSet (relSet L)) (hU : MeasurableSet (relSet U)) :
    MeasurableSet {z : (α × α) × α | z.2 ∈ jointsect L U z.1} := by
  exact (hL.preimage (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).inter
    (hU.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

lemma double_integral (hL : MeasurableSet (relSet L)) (hU : MeasurableSet (relSet U))
    (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)) :
    (iid μ (n+2)).real (doubleTag L U n i j) =
      ∫ z : α × α, if z ∈ cross L U then (areal μ L U z)^n else 0 ∂(μ.prod μ) := by
  classical
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => α) i
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) j
  let e : (Fin (n+2) → α) → (α × α) × (Fin n → α) :=
    fun z => ((z i,z (i.succAbove j)),fun k => z (i.succAbove (j.succAbove k)))
  have hp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) i
  have hp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) j
  have hp3 := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ μ (iid μ n))
  have hp : MeasurePreserving e (iid μ (n+2)) ((μ.prod μ).prod (iid μ n)) := by
    exact hp3.comp ((MeasurePreserving.id μ).prod hp2 |>.comp hp1)
  let B : Set ((α × α) × (Fin n → α)) :=
    {z | z.1 ∈ cross L U ∧ ∀ k, z.2 k ∈ jointsect L U z.1}
  have hB : MeasurableSet B := by
    have E : B = {z | z.1 ∈ cross L U} ∩ ⋂ k : Fin n, {z | z.2 k ∈ jointsect L U z.1} := by ext z; simp [B]
    rw [E]
    exact ((cross_meas L U hL hU).preimage measurable_fst).inter
      (MeasurableSet.iInter (fun k => (joint_meas L U hL hU).preimage
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))))
  have hpre : e ⁻¹' B = doubleTag L U n i j := by
    ext z
    constructor
    · intro hz
      change ((L (z (i.succAbove j)) (z i) ∧ U (z i) (z (i.succAbove j))) ∧
        ∀ k : Fin n, L (z (i.succAbove (j.succAbove k))) (z i) ∧
        U (z (i.succAbove (j.succAbove k))) (z (i.succAbove j))) at hz
      constructor
      · intro k hk
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
        by_cases hl : l=j
        · simpa [hl] using hz.1.1
        · obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq hl
          exact (hz.2 m).1
      · intro k hk
        by_cases hi : k=i
        · simpa [hi] using hz.1.2
        · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
          have hl : l≠j := fun he => hk (by rw [he])
          obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq hl
          exact (hz.2 m).2
    · intro hz
      change ((L (z (i.succAbove j)) (z i) ∧ U (z i) (z (i.succAbove j))) ∧
        ∀ k : Fin n, L (z (i.succAbove (j.succAbove k))) (z i) ∧
        U (z (i.succAbove (j.succAbove k))) (z (i.succAbove j)))
      exact ⟨⟨hz.1 _ (Fin.succAbove_ne _ _),hz.2 _ (Fin.ne_succAbove _ _)⟩,
        fun k => ⟨hz.1 _ (Fin.succAbove_ne _ _), hz.2 _ (fun he => Fin.succAbove_ne j k (Fin.succAbove_right_inj.mp he))⟩⟩
  have mass := hp.measure_preimage hB.nullMeasurableSet
  rw [hpre,Measure.prod_apply hB] at mass
  have hsec (z : α × α) : MeasurableSet (jointsect L U z) :=
    (section_meas L hL z.1).inter (section_meas U hU z.2)
  have hformula (z : α × α) :
      iid μ n (Prod.mk z ⁻¹' B) =
        if z ∈ cross L U then (μ (jointsect L U z))^n else 0 := by
    by_cases hz : z ∈ cross L U
    · have heq : Prod.mk z ⁻¹' B = Set.pi univ (fun _ : Fin n => jointsect L U z) := by
        ext f; simp [B,hz]
      rw [heq,if_pos hz,iid,Measure.pi_pi _ _]
      simp
    · have heq : Prod.mk z ⁻¹' B = ∅ := by ext f; simp [B,hz]
      rw [heq,if_neg hz,measure_empty]
  simp_rw [hformula] at mass
  unfold Measure.real
  rw [mass,← integral_toReal]
  · congr 1; funext z; by_cases hz : z∈cross L U <;> simp [hz,areal,Measure.real,ENNReal.toReal_pow]
  · exact (Measurable.ite (cross_meas L U hL hU)
        ((measurable_measure_prodMk_left (joint_meas L U hL hU)).pow_const n) measurable_const).aemeasurable
  · exact Filter.Eventually.of_forall (fun z => by split_ifs; exact ENNReal.pow_lt_top (measure_lt_top μ _); simp)

lemma inter_lower (hL : MeasurableSet (relSet L)) (hU : MeasurableSet (relSet U)) (z : α × α) :
    1-(relRank μ L hL).r z.1-(relRank μ U hU).r z.2 ≤ areal μ L U z := by
  have H := measureReal_union_add_inter (μ := μ) (s := sect L z.1) (t := sect U z.2) (section_meas U hU z.2)
  have H1 : μ.real (sect L z.1 ∪ sect U z.2) ≤ 1 := measureReal_le_one
  dsimp [relRank,areal,jointsect]
  linarith

theorem actual_joint (hL : MeasurableSet (relSet L)) (hU : MeasurableSet (relSet U))
    (hLa : ∀ x y, L x y → ¬ L y x) (hUa : ∀ x y, U x y → ¬ U y x)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (hcross : ∀ᵐ z : α × α ∂(μ.prod μ),
      (relRank μ L hL).r z.1 ≤ δ → (relRank μ U hU).r z.2 ≤ δ → z ∈ cross L U)
    (n : ℕ) :
    moment (relRank μ L hL) μ (n+2) * moment (relRank μ U hU) μ (n+2) -
      73/((n+2:ℕ):ℝ) - 6*Real.exp (-((n+2:ℕ):ℝ)*δ/2) ≤
      (iid μ (n+2)).real (win L (n+2) ∩ win U (n+2)) := by
  let R := relRank μ L hL
  let S := relRank μ U hU
  have H := rank_joint_bound R S μ μ (rel_moment_bound μ L hL hLa)
      (rel_moment_bound μ U hU hUa) (n:=n+2) (by omega) hd hd'
  have I : Integrable (fun z : α × α => if z ∈ cross L U then (areal μ L U z)^n else 0) (μ.prod μ) := by
    apply bint (C := 1)
    · apply Measurable.ite (cross_meas L U hL hU)
      · exact ((measurable_measure_prodMk_left (joint_meas L U hL hU)).ennreal_toReal).pow_const n
      · exact measurable_const
    · intro z; split_ifs
      · unfold areal
        rw [abs_of_nonneg (pow_nonneg (show 0 ≤ μ.real (jointsect L U z) from ENNReal.toReal_nonneg) _)]
        exact pow_le_one₀ ENNReal.toReal_nonneg measureReal_le_one
      · norm_num
  have K := integral_mono_ae (pairint R S μ μ (n+2) hd') I (by
    filter_upwards [hcross] with z hz
    change pair (n+2) δ (R.r z.1) (S.r z.2) ≤ _
    unfold pair
    split_ifs with h h'
    · apply pow_le_pow_left₀
      · linarith [h.1,h.2,hd']
      · exact inter_lower μ L U hL hU z
    · exact False.elim (h' (hz h.1 h.2))
    · exact pow_nonneg ENNReal.toReal_nonneg _
    · rfl)
  let A : Fin (n+2) × Fin (n+1) → Set (Fin (n+2) → α) := fun k => doubleTag L U n k.1 k.2
  have E : (⋃ k, A k) ⊆ win L (n+2) ∩ win U (n+2) := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    exact ⟨mem_iUnion.mpr ⟨k.1,hk.1⟩,mem_iUnion.mpr ⟨k.1.succAbove k.2,hk.2⟩⟩
  have HM := measureReal_mono (μ := iid μ (n+2)) E
  rw [measureReal_iUnion_fintype (double_disj L U hLa hUa n) (fun k => double_meas L U hL hU n k.1 k.2)] at HM
  have HE (k : Fin (n+2) × Fin (n+1)) :
    (iid μ (n+2)).real (doubleTag L U n k.1 k.2) = ∫ z : α × α, if z ∈ cross L U then (areal μ L U z)^n else 0 ∂(μ.prod μ) :=
    double_integral μ L U hL hU n k.1 k.2
  simp_rw [HE] at HM
  simp [Fintype.card_prod] at HM
  have hn0 : 0 ≤ ((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1) := by push_cast; exact mul_nonneg (by positivity) (by linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n])
  apply H.trans
  apply (mul_le_mul_of_nonneg_left K hn0).trans
  push_cast at HM ⊢
  nlinarith
end
end RRRZ
#print axioms RRRZ.double_integral
#print axioms RRRZ.actual_joint
