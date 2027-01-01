import LpParts
import DomConv
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.Normed.Operator.Bilinear

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace Family
variable (D : Family (Lp ℝ p ν)) (P : Duality ν p q) (m aplus : Lp ℝ p ν)
variable (hB : D.B = Densities ν p)
variable (hm : m ∈ D.B) (hp : aplus ∈ D.B)
variable (hlo : ∀ r ∈ D.J, D.G m < r) (hhi : ∀ r ∈ D.J, r < D.G aplus)

include hB hm hp hlo hhi in
theorem strong_mono_sequence (hq : q ≠ ∞)
    (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (hinterval : ∀ r ∈ D.J, a ≤ r ∧ r ≤ b)
    (r : ℝ) (hr : r ∈ D.J) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ D.J)
    (hlim : Tendsto u atTop (𝓝 r)) (hmon : Monotone u ∨ Antitone u)
    (hweak : ∀ x : Lp ℝ p ν, Tendsto (fun n => D.K m (u n) x) atTop (𝓝 (D.K m r x))) :
    Tendsto (fun n => k ν p q D P m (u n)) atTop (𝓝 (k ν p q D P m r)) := by
  let fp := fun n => Pos ν p q D P m (u n)
  let fn := fun n => Neg ν p q D P aplus (u n)
  have hpa := Pos_anti ν p q D P m hB hm hlo
  have hnm := Neg_mono ν p q D P aplus hB hp hhi
  have hpm : Monotone fp ∨ Antitone fp := by
    rcases hmon with hm'|ha'
    · exact Or.inr fun i j hij => hpa (hu i) (hu j) (hm' hij)
    · exact Or.inl fun i j hij => hpa (hu j) (hu i) (ha' hij)
  have hnn : Monotone fn ∨ Antitone fn := by
    rcases hmon with hm'|ha'
    · exact Or.inl fun i j hij => hnm (hu i) (hu j) (hm' hij)
    · exact Or.inr fun i j hij => hnm (hu j) (hu i) (ha' hij)
  obtain ⟨fp',hp'⟩ := mono_bounded ν q hq fp (Pos ν p q D P m a) hpm
    (fun n => le_sup_right) (fun n => hpa ha (hu n) (hinterval _ (hu n)).1)
  obtain ⟨fn',hn'⟩ := mono_bounded ν q hq fn (Neg ν p q D P aplus b) hnn
    (fun n => le_sup_right) (fun n => hnm (hu n) hb (hinterval _ (hu n)).2)
  have hu' : Tendsto u atTop (𝓝[D.J] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hu⟩
  have hg := ((D.gamma_regular m aplus hm hp hlo hhi).1 r hr).tendsto.comp hu'
  let z := fp' - D.gamma m aplus r • fn'
  have hz : Tendsto (fun n => k ν p q D P m (u n)) atTop (𝓝 z) := by
    apply (hp'.sub (hg.smul hn')).congr'
    exact Eventually.of_forall fun n => (k_split ν p q D P m aplus hm hp hlo hhi (u n) (hu n)).symm
  have hclm := P.iso.continuous.continuousAt.tendsto.comp hz
  have heq : P.iso z = D.K m r := by
    ext x
    have h₁ := ((ContinuousLinearMap.apply ℝ ℝ x).continuous.continuousAt.tendsto.comp hclm)
    have h₂ : Tendsto (fun n => D.K m (u n) x) atTop (𝓝 (P.iso z x)) := by
      simpa [Function.comp_def,k] using h₁
    exact tendsto_nhds_unique h₂ (hweak x)
  have hz' : z = k ν p q D P m r := by rw [k,← heq,P.iso.symm_apply_apply]
  simpa [hz'] using hz

include hB hm hp hlo hhi in
theorem strong_sequence (hq : q ≠ ∞)
    (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (hinterval : ∀ r ∈ D.J, a ≤ r ∧ r ≤ b)
    (r : ℝ) (hr : r ∈ D.J) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ D.J)
    (hlim : Tendsto u atTop (𝓝 r))
    (hweak : ∀ x : Lp ℝ p ν, Tendsto (fun n => D.K m (u n) x) atTop (𝓝 (D.K m r x))) :
    Tendsto (fun n => k ν p q D P m (u n)) atTop (𝓝 (k ν p q D P m r)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) (u ∘ ns)
  have hmon : Monotone (fun n => u (ns (ms n))) ∨ Antitone (fun n => u (ns (ms n))) := by
    rcases hms with hms|hms
    · exact Or.inl (fun i j hij => by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact hms i j hlt
        · exact le_rfl)
    · exact Or.inr (fun i j hij => by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact (lt_of_not_ge (hms i j hlt)).le
        · exact le_rfl)
  let us : ℕ → ℝ := fun n => u (ns (ms n))
  have hms' := ms.strictMono.tendsto_atTop
  have hcomp := hns.comp hms'
  refine ⟨ms, strong_mono_sequence ν p q D P m aplus hB hm hp hlo hhi hq a b ha hb hinterval r hr
    us (fun n => hu _) (hlim.comp hcomp) hmon (fun x => (hweak x).comp hcomp)⟩

include P hB hm hp hlo hhi in
theorem strong_K_on (hq : q ≠ ∞)
    (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (hinterval : ∀ r ∈ D.J, a ≤ r ∧ r ≤ b)
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set (Lp ℝ p ν))) :
    ContinuousOn (D.K m) D.J := by
  intro r hr
  apply tendsto_of_seq_tendsto
  intro u hu
  have hmem := (tendsto_nhdsWithin_iff.mp hu).2
  classical
  let v : ℕ → ℝ := fun n => if u n ∈ D.J then u n else r
  have hv : ∀ n, v n ∈ D.J := by intro n; dsimp [v]; split <;> assumption
  have heq : u =ᶠ[atTop] v := by
    filter_upwards [hmem] with n hn
    simp [v,hn]
  have hvt : Tendsto v atTop (𝓝 r) := (tendsto_nhdsWithin_iff.mp hu).1.congr' heq
  have hvt' : Tendsto v atTop (𝓝[D.J] r) := hu.congr' heq
  have hweak := fun x => ((D.weak_cont m aplus hm hp hlo hhi a b ha hb hinterval C hC hcone hdense x) r hr).tendsto.comp hvt'
  have hk := strong_sequence ν p q D P m aplus hB hm hp hlo hhi hq a b ha hb hinterval r hr
    v hv hvt hweak
  have hclm := P.iso.continuous.continuousAt.tendsto.comp hk
  have htarget : Tendsto (fun n => D.K m (v n)) atTop (𝓝 (D.K m r)) := by
    simpa [Function.comp_def,k] using hclm
  apply htarget.congr'
  filter_upwards [heq] with n hn
  change u n = v n at hn
  change D.K m (v n) = D.K m (u n)
  rw [hn]

include P hB hm hp hlo hhi in
theorem strong_Z_on (hq : q ≠ ∞)
    (a b : ℝ) (ha : a ∈ D.J) (hb : b ∈ D.J)
    (hinterval : ∀ r ∈ D.J, a ≤ r ∧ r ≤ b)
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set (Lp ℝ p ν))) :
    ContinuousOn D.Z D.J := by
  have hc := strong_K_on ν p q D P m aplus hB hm hp hlo hhi hq a b ha hb hinterval C hC hcone hdense
  have hinv := hc.norm.inv₀ (fun r hr => (D.norm_K_pos m hm hlo r hr).ne')
  apply (hinv.smul hc).congr
  intro r hr
  ext x
  change D.Z r x = ‖D.K m r‖⁻¹ * D.K m r x
  rw [D.normalize m hm hlo r hr x,div_eq_mul_inv,mul_comm]

end Family
end
end Steinwart
