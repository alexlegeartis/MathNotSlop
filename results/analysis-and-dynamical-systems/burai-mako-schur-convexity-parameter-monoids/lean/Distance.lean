import Base
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
open Set Metric Filter Topology
namespace BM
noncomputable section

def clipped (M : Set ℝ) (r : ℝ) : ℝ := min 1 (infDist r M)

lemma clipped_bounds (M : Set ℝ) (r : ℝ) : clipped M r∈Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one infDist_nonneg,min_le_left _ _⟩
lemma clipped_zero {M : Set ℝ} {r : ℝ} (hr : r∈M) : clipped M r=0 := by
  simp [clipped,infDist_zero_of_mem hr]
lemma clipped_pos {M : Set ℝ} (hM : Monoid01 M) (hc : IsClosed M) {r : ℝ} (hr : r∉M) :
    0<clipped M r := by
  refine lt_min zero_lt_one ?_
  exact lt_of_le_of_ne infDist_nonneg (Ne.symm (fun E=>hr ((hc.mem_iff_infDist_zero ⟨1,hM.one⟩).2 E)))
lemma clipped_le_dist {M : Set ℝ} {r m : ℝ} (hm : m∈M) : clipped M r≤|r-m| :=
  (min_le_right _ _).trans (by simpa [Real.dist_eq] using infDist_le_dist_of_mem (x:=r) hm)

lemma scale_infDist {M : Set ℝ} (hM : Monoid01 M) {q : ℝ} (hq : q∈M) (r : ℝ) :
    infDist (q*r) M≤q*infDist r M := by
  have hq0 := (hM.subset hq).1
  rcases hq0.eq_or_lt with he|hp
  · have H : (0:ℝ)∈M := he ▸ hq
    rw [←he,zero_mul,zero_mul,infDist_zero_of_mem H]
  · have H : infDist (q*r) M/q ≤ infDist r M := by
      apply (le_infDist ⟨1,hM.one⟩).2
      intro m hm
      apply (div_le_iff₀ hp).2
      calc
        _ ≤ dist (q*r) (q*m) := infDist_le_dist_of_mem (hM.mul q hq m hm)
        _ = dist r m*q := by
          rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hp]
          ring
    exact (div_le_iff₀ hp).1 H |>.trans_eq (mul_comm _ _)

lemma clipped_scale {M : Set ℝ} (hM : Monoid01 M) {q : ℝ} (hq : q∈M) (r : ℝ) :
    clipped M (q*r)≤clipped M r := by
  unfold clipped
  apply min_le_min le_rfl
  calc
    _ ≤ q*infDist r M := scale_infDist hM hq r
    _ ≤ _ := mul_le_of_le_one_left infDist_nonneg (hM.subset hq).2

lemma clipped_lip_add (M : Set ℝ) (r s : ℝ) :
    clipped M r≤clipped M s+dist r s := by
  unfold clipped
  calc
    _ ≤ min (1+dist r s) (infDist s M+dist r s) :=
      min_le_min (le_add_of_nonneg_right dist_nonneg) infDist_le_infDist_add_dist
    _ = _ := min_add_add_right _ _ _

lemma clipped_lip (M : Set ℝ) : LipschitzWith 1 (clipped M) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [clipped_lip_add M s r,dist_comm s r],
    by linarith [clipped_lip_add M r s]⟩
lemma clipped_cont (M : Set ℝ) : Continuous (clipped M) := (clipped_lip M).continuous

lemma clipped_large {M : Set ℝ} (hM : Monoid01 M) {r : ℝ} (hr : 2≤r) :
    clipped M r=1 := by
  apply min_eq_left
  apply (le_infDist ⟨1,hM.one⟩).2
  intro m hm
  have h : m≤1 := (hM.subset hm).2
  rw [Real.dist_eq,abs_of_nonneg (by linarith)]
  linarith

lemma radial_lipschitz (M : Set ℝ) : LipschitzWith 2 (radial (clipped M)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have H := (clipped_lip M).dist_le_mul |p.1-p.2| |q.1-q.2|
  unfold radial
  refine H.trans ?_
  simp only [NNReal.coe_one,one_mul,NNReal.coe_ofNat,Prod.dist_eq,Real.dist_eq]
  have Habs : abs (|p.1-p.2| - |q.1-q.2|) ≤ |(p.1-p.2)-(q.1-q.2)| := abs_abs_sub_abs_le_abs_sub _ _
  have E : (p.1-p.2)-(q.1-q.2)=(p.1-q.1)-(p.2-q.2) := by ring
  rw [E] at Habs
  exact Habs.trans ((abs_sub _ _).trans (by linarith [le_max_left |p.1-q.1| |p.2-q.2|,le_max_right |p.1-q.1| |p.2-q.2|]))

theorem lipschitz_realization {M : Set ℝ} (hM : Monoid01 M) (hc : IsClosed M) :
    ∃ f : Pair→ℝ, Sym f ∧ (∀ p, f p∈Icc (0:ℝ) 1) ∧ LipschitzWith 2 f ∧ params f=M := by
  refine ⟨radial (clipped M),radial_sym _,fun p=>clipped_bounds M _,radial_lipschitz M,?_⟩
  apply radial_realize hM (fun q hq r _=>clipped_scale hM hq r) (clipped_zero hM.one)
  exact fun q _ hq=>clipped_pos hM hc hq

theorem lsc_classification (M : Set ℝ) :
    Monoid01 M ∧ IsClosed M ↔
      ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ LowerSemicontinuous f ∧ params f=M := by
  constructor
  · rintro ⟨hM,hc⟩
    obtain ⟨f,hs,hb,hl,he⟩ := lipschitz_realization hM hc
    exact ⟨f,hs,hb,hl.continuous.lowerSemicontinuous,he⟩
  · rintro ⟨f,_,_,hl,rfl⟩
    exact ⟨params_monoid f,params_closed hl⟩

theorem continuous_classification (M : Set ℝ) :
    Monoid01 M ∧ IsClosed M ↔
      ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ Continuous f ∧ params f=M := by
  constructor
  · rintro ⟨hM,hc⟩
    obtain ⟨f,hs,hb,hl,he⟩ := lipschitz_realization hM hc
    exact ⟨f,hs,hb,hl.continuous,he⟩
  · rintro ⟨f,_,_,hl,rfl⟩
    exact ⟨params_monoid f,params_closed hl.lowerSemicontinuous⟩

lemma monoid_pow {M : Set ℝ} (hM : Monoid01 M) {a : ℝ} (ha : a∈M) (n : ℕ) : a^n∈M := by
  induction n with
  | zero => simpa using hM.one
  | succ n ih => rw [pow_succ]; exact hM.mul _ ih _ ha

lemma monoid_zero_or_one {M : Set ℝ} (hM : Monoid01 M) (hc : IsClosed M) :
    (0:ℝ)∈M ∨ M={1} := by
  by_cases h0 : (0:ℝ)∈M
  · exact Or.inl h0
  · right
    apply Subset.antisymm
    · intro a ha
      have h := hM.subset ha
      by_contra hn
      have hlt : a<1 := lt_of_le_of_ne h.2 (fun e=>hn (by simpa using e))
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h.1 hlt
      exact h0 (hc.mem_of_tendsto ht (Eventually.of_forall (monoid_pow hM ha)))
    · intro a ha
      have he : a=1 := ha
      rw [he]; exact hM.one
end
end BM
