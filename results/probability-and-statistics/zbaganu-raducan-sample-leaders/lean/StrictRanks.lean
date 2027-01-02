import GoodTypes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

section
-- Previously CountTypes.lean; section keeps its local opens independent.
open Set Filter MeasureTheory Topology
namespace ZR
noncomputable section
abbrev TPerm := Equiv.Perm (Fin 3)
def swA : TPerm := Equiv.swap 0 2
def swB : TPerm := Equiv.swap 1 2
def pullE {n : ℕ} (σ : TPerm) (E : Set (Fin n → ℝ × ℝ)) :=
  {v : Fin n → Obs | point ∘ relabel σ v ∈ E}
lemma mp_pull {n : ℕ} (σ : TPerm) (E : Set (Fin n → ℝ × ℝ)) (he : MeasurableSet E) :
    MeasurableSet (pullE σ E) ∧ (iid typeLaw n).real (pullE σ E) = (iid segLaw n).real E := by
  have m : MeasurePreserving (Prod.map σ (id : ℝ → ℝ)) typeLaw typeLaw :=
    mp_prod (type_perm_mp σ) (MeasurePreserving.id radU)
  have h := iid_map typeLaw segLaw (point_mp.comp m) n
  exact ⟨h.measurable he, mp_real h he⟩
def ind {X : Type*} (E : Set X) : X → ℝ := E.indicator 1
lemma ind_bds {X : Type*} (E : Set X) (x : X) : 0 ≤ ind E x ∧ ind E x ≤ 1 := by
  by_cases hx : x ∈ E <;> simp [ind,hx]
lemma count_err {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B C D : Set X} (a : MeasurableSet A) (b : MeasurableSet B)
    (c : MeasurableSet C) (d : MeasurableSet D)
    (h : ∀ᵐ x ∂μ, x ∉ D → ind A x + ind B x + ind C x = 1) :
    |μ.real A + μ.real B + μ.real C - 1| ≤ 2 * μ.real D := by
  have hi {S : Set X} (hm : MeasurableSet S) : Integrable (ind S) μ :=
    (integrable_const (1:ℝ)).indicator hm
  have hf := (((hi a).add (hi b)).add (hi c)).sub (integrable_const (1:ℝ))
  have inequality : ∫ x, ‖ind A x + ind B x + ind C x - 1‖ ∂μ ≤ ∫ x, 2*ind D x ∂μ := by
    refine integral_mono_ae hf.norm ((hi d).const_mul _) ?_
    filter_upwards [h] with x hx
    change ‖ind A x + ind B x + ind C x - 1‖ ≤ 2*ind D x
    rw [Real.norm_eq_abs]
    by_cases hd : x ∈ D
    · rw [show ind D x=1 by simp [ind,hd]]
      rw [abs_le]; constructor <;> linarith [(ind_bds A x).1,(ind_bds A x).2,
        (ind_bds B x).1,(ind_bds B x).2,(ind_bds C x).1,(ind_bds C x).2]
    · rw [hx hd]; norm_num; exact (ind_bds D x).1
  have e := (norm_integral_le_integral_norm (μ:=μ) (fun x => ind A x + ind B x + ind C x - 1)).trans inequality
  have iab : Integrable (fun x => ind A x + ind B x) μ := (hi a).add (hi b)
  have iabc : Integrable (fun x => ind A x + ind B x + ind C x) μ := iab.add (hi c)
  rw [integral_sub iabc (integrable_const (1:ℝ)),
    integral_add iab (hi c),integral_add (hi a) (hi b),
    integral_const,integral_const_mul,Real.norm_eq_abs] at e
  unfold ind at e
  simpa only [integral_indicator_one a,integral_indicator_one b,integral_indicator_one c,
    integral_indicator_one d,probReal_univ,smul_eq_mul,mul_one] using e
lemma rank_counts {n : ℕ} {v : Fin n → Obs} (hv : v ∉ bad n)
    (bd : ∀ i, (v i).2 ≤ 1/4) (hi : Function.Injective (fun i => (v i).2)) :
    (ind (pullE 1 (G pairOrder n)) v + ind (pullE swA (G pairOrder n)) v = 1) ∧
    (ind (pullE 1 (L pairOrder n)) v + ind (pullE swB (L pairOrder n)) v = 1) ∧
    (ind (pullE 1 (C pairOrder n)) v + ind (pullE swA (C pairOrder n)) v +
      ind (pullE swB (C pairOrder n)) v = 1) := by
  classical
  obtain ⟨r,hr,hin⟩ := ranks_exist hv hi
  have e := rank_spec v bd r hr 1
  have f := rank_spec v bd r hr swA
  have g := rank_spec v bd r hr swB
  have i : r 0 ≠ r 1 := hin.ne (by decide)
  have j : r 0 ≠ r 2 := hin.ne (by decide)
  have k : r 1 ≠ r 2 := hin.ne (by decide)
  have h0 : (1 : TPerm).symm 0 = 0 := rfl
  have h1 : (1 : TPerm).symm 1 = 1 := rfl
  have h2 : (1 : TPerm).symm 2 = 2 := rfl
  simp only [h0,h1,h2,show swA.symm 0=2 by decide,show swA.symm 1=1 by decide,
    show swA.symm 2=0 by decide,show swB.symm 0=0 by decide,show swB.symm 1=2 by decide,
    show swB.symm 2=1 by decide] at e f g
  simp only [ind,indicator,pullE,mem_setOf_eq,C,mem_inter_iff,e.1,e.2,f.1,f.2,g.1,g.2,Pi.one_apply]
  constructor
  · split_ifs <;> norm_num <;> grind
  constructor
  · split_ifs <;> norm_num <;> grind
  · split_ifs <;> norm_num <;> grind
end
end ZR
end

section
-- Previously SegLimits.lean; section keeps its local opens independent.
open MeasureTheory Set Filter Topology
namespace ZR
noncomputable section
lemma seg_limits :
    Tendsto (a pairOrder segLaw) atTop (𝓝 (1/2)) ∧
    Tendsto (b pairOrder segLaw) atTop (𝓝 (1/2)) ∧
    Tendsto (c pairOrder segLaw) atTop (𝓝 (1/3)) := by
  let d := fun n => (iid typeLaw n).real (bad n)
  have td : Tendsto d atTop (𝓝 0) := bad_limit
  have step (u : ℕ → ℝ) (l : ℝ) (hu : ∀ n, |u n-l| ≤ d n) : Tendsto u atTop (𝓝 l) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hu n) td
  constructor
  · apply step
    intro n
    obtain ⟨h1,e1⟩ := mp_pull 1 _ (G_meas pairOrder n)
    obtain ⟨h2,e2⟩ := mp_pull swA _ (G_meas pairOrder n)
    have err := count_err (μ:=iid typeLaw n) h1 h2 (show MeasurableSet (∅ : Set (Fin n → Obs)) from MeasurableSet.empty) (bad_ms n)
      ((nice n).mono fun v hv h => by simpa [ind] using (rank_counts h hv.1 hv.2).1)
    rw [e1,e2,measureReal_empty,add_zero,abs_le] at err
    unfold a d; rw [abs_le]; constructor <;> linarith [err.1,err.2]
  constructor
  · apply step
    intro n
    obtain ⟨h1,e1⟩ := mp_pull 1 _ (L_meas pairOrder n)
    obtain ⟨h2,e2⟩ := mp_pull swB _ (L_meas pairOrder n)
    have err := count_err (μ:=iid typeLaw n) h1 h2 (show MeasurableSet (∅ : Set (Fin n → Obs)) from MeasurableSet.empty) (bad_ms n)
      ((nice n).mono fun v hv h => by simpa [ind] using (rank_counts h hv.1 hv.2).2.1)
    rw [e1,e2,measureReal_empty,add_zero,abs_le] at err
    unfold b d; rw [abs_le]; constructor <;> linarith [err.1,err.2]
  · apply step
    intro n
    obtain ⟨h1,e1⟩ := mp_pull 1 _ (C_meas pairOrder n)
    obtain ⟨h2,e2⟩ := mp_pull swA _ (C_meas pairOrder n)
    obtain ⟨h3,e3⟩ := mp_pull swB _ (C_meas pairOrder n)
    have err := count_err (μ:=iid typeLaw n) h1 h2 h3 (bad_ms n)
      ((nice n).mono fun v hv h => (rank_counts h hv.1 hv.2).2.2)
    rw [e1,e2,e3,abs_le] at err
    unfold c d; rw [abs_le]; constructor <;> linarith [err.1,err.2,
      show 0 ≤ (iid typeLaw n).real (bad n) from measureReal_nonneg]
end
end ZR
end
