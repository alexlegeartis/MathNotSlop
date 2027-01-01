import Base
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FunProp
open Filter Set
open scoped Topology
namespace ExpStar
noncomputable section
abbrev PairR (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
variable {n : ℕ} {p : PairR n}
lemma near_pos {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X] {u : X}
    (f : X → ι → ℝ) (hf : Continuous f) (hp : PositiveRates (f u)) :
    ∀ᶠ y in 𝓝 u, PositiveRates (f y) := by
  unfold PositiveRates
  apply eventually_all.mpr
  intro i
  exact ((continuous_apply i).comp hf).continuousAt.eventually (lt_mem_nhds (hp i))
lemma near_strict {ι : Type*} [LinearOrder ι] [Finite ι] {X : Type*} [TopologicalSpace X] {u : X}
    (f : X → ι → ℝ) (hf : Continuous f) (hp : StrictMono (f u)) :
    ∀ᶠ y in 𝓝 u, StrictMono (f y) := by
  have H : ∀ᶠ y in 𝓝 u, ∀ i j : ι, i < j → f y i < f y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have he := (isOpen_lt ((continuous_apply i).comp hf)
        ((continuous_apply j).comp hf)).eventually_mem (x := u) (hp h)
      exact he.mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h' => (h h').elim
  exact H.mono fun _ hy _ _ hij => hy _ _ hij
lemma near_distinct (hd : ∀ i j, p.1 i ≠ p.2 j) :
    ∀ᶠ q in 𝓝 p, ∀ i j, q.1 i ≠ q.2 j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  exact (isClosed_eq (show Continuous (fun q : PairR n => q.1 i) by fun_prop)
    (show Continuous (fun q : PairR n => q.2 j) by fun_prop)).isOpen_compl.eventually_mem
      (x := p) (hd i j)
lemma near_maj (hm : StrictMajorized p.1 p.2) :
    ∀ᶠ q in 𝓝 p, (∑ i, q.1 i) = (∑ i, q.2 i) → StrictMajorized q.1 q.2 := by
  let S := fun k : Fin n => Finset.univ.filter (fun i : Fin n => i.val < k.val)
  have he : ∀ᶠ q in 𝓝 p, ∀ k : Fin n, 0 < k.val →
      (∑ i ∈ S k, q.2 i) < ∑ i ∈ S k, q.1 i := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : 0 < k.val
    · have H := (isOpen_lt (show Continuous (fun q : PairR n => ∑ i ∈ S k, q.2 i) by fun_prop)
        (show Continuous (fun q : PairR n => ∑ i ∈ S k, q.1 i) by fun_prop)).eventually_mem
          (x := p) (hm.2.2.2 _ hk k.isLt)
      exact H.mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [near_strict (u := p) Prod.fst continuous_fst hm.1,
    near_strict (u := p) Prod.snd continuous_snd hm.2.1, he] with q h1 h2 h3
  exact fun eq => ⟨h1,h2,eq,fun k hk hkn => h3 ⟨k,hkn⟩ hk⟩
lemma near_cross [NeZero n] {c s t : ℝ} (hc : 0 < c) (hs : 0 < s) (hst : s ≤ t)
    (h1 : cdf p.2 (c*s) < cdf p.1 s) (h2 : cdf p.1 t < cdf p.2 (c*t)) :
    ∀ᶠ q in 𝓝 p, PositiveRates q.1 → PositiveRates q.2 → ¬Star q.1 q.2 := by
  have L (x : ℝ) : Continuous (fun q : PairR n => cdf q.1 x) := by unfold cdf oneCDF; fun_prop
  have R (x : ℝ) : Continuous (fun q : PairR n => cdf q.2 x) := by unfold cdf oneCDF; fun_prop
  filter_upwards [(isOpen_lt (R (c*s)) (L s)).eventually_mem (x := p) h1,
    (isOpen_lt (L t) (R (c*t))).eventually_mem (x := p) h2] with q a b
  intro hl hr
  exact nonstar_cross hl hr hc hs hst (le_of_lt a) b
end
end ExpStar
