import Core
import Moment
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι : Type*} [LinearOrder ι]
abbrev Pair (β : ι) := Finset (Iic β) × ℕ
def encodePair (hc : ∀ β : ι, Countable (Iic β)) (β : ι) : Pair β ↪ ℕ := by
  letI : Countable (Iic β) := hc β
  exact ⟨(Countable.exists_injective_nat (Pair β)).choose,
    (Countable.exists_injective_nat (Pair β)).choose_spec⟩

def window (hc : ∀ β : ι, Countable (Iic β)) (β : ι) (n : ℕ) : Finset (Pair β) :=
  (((Finset.range (n+1)).finite_toSet).preimage_embedding (encodePair hc β)).toFinset

lemma window_mem (hc : ∀ β : ι, Countable (Iic β)) (β : ι) (n : ℕ) (u : Pair β)
    (hu : encodePair hc β u ≤ n) : u ∈ window hc β n := by
  simp [window,hu,Nat.lt_succ_iff]

variable (r : Finset ι → ℕ → ℕ → ℕ → ℕ)
def weight (hc : ∀ β : ι, Countable (Iic β)) (β : ι) (n D : ℕ) : ℕ :=
  max 1 ((window hc β n).sup (fun u => r (u.1.map (Function.Embedding.subtype _)) u.2 n D))

lemma weight_pos (hc : ∀ β : ι, Countable (Iic β)) (β : ι) (n D : ℕ) :
    1 ≤ weight r hc β n D := le_max_left _ _

lemma weight_eventual (hc : ∀ β : ι, Countable (Iic β)) (A : Finset ι) (R : ℕ)
    (β : ι) (hβ : ∀ i ∈ A, i ≤ β) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ D, r A R n D ≤ weight r hc β n D := by
  classical
  let u : Pair β := (A.subtype (· ≤ β), R)
  have he : u.1.map (Function.Embedding.subtype _) = A :=
    Finset.subtype_map_of_mem hβ
  refine ⟨encodePair hc β u,fun n hn D => ?_⟩
  have H := Finset.le_sup (f:=fun u : Pair β => r (u.1.map (Function.Embedding.subtype _)) u.2 n D)
    (window_mem hc β n u hn)
  rw [he] at H
  exact H.trans (le_max_right _ _)

def selector (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ) (n D : ℕ) (a : E ι) : ℝ :=
  2 + (((Finset.range (n+1)).sup (fun R => r ∅ R n D)):ℕ) +
    (n:ℝ) * ∑ j ∈ Finset.range (n+1), |L (fun i => t i ^ j * (weight r hc i n D : ℝ)) a|

lemma selector_cont (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ) (n D : ℕ) :
    Continuous (selector r hc t n D) := by
  unfold selector
  exact continuous_const.add (continuous_const.mul
    (continuous_finset_sum _ (fun j _ => (L_cont _).abs)))

lemma selector_ge (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ) (n D : ℕ) (a : E ι) :
    2 ≤ selector r hc t n D a := by
  unfold selector
  have H : 0 ≤ ∑ j ∈ Finset.range (n+1), |L (fun i => t i ^ j * (weight r hc i n D : ℝ)) a| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP : 0 ≤ (n:ℝ) * (∑ j ∈ Finset.range (n+1), |L (fun i => t i ^ j * (weight r hc i n D : ℝ)) a|) := mul_nonneg (by positivity) H
  have hB : 0 ≤ (((Finset.range (n+1)).sup (fun R => r ∅ R n D):ℕ):ℝ) := by positivity
  linarith

theorem adaptive (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ) (ht : Function.Injective t) :
    ∃ U : ℕ → ℕ → E ι → ℝ,
      (∀ n D, Continuous (U n D)) ∧ (∀ n D a, 2 ≤ U n D a) ∧
      ∀ A R, 1 ≤ R → ∃ N, ∀ n ≥ N, ∀ D a, a ∈ ann A R → (r A R n D : ℝ)+2 ≤ U n D a := by
  classical
  refine ⟨selector r hc t,selector_cont r hc t,selector_ge r hc t,fun A R hR => ?_⟩
  by_cases hn : A.Nonempty
  · let β := A.max' hn
    have hb : β ∈ A := A.max'_mem hn
    have hβ : ∀ i ∈ A, i ≤ β := fun i hi => A.le_max' i hi
    obtain ⟨C,hC,J,hM⟩ := moment_bound t ht A β hb
    obtain ⟨N,hN⟩ := weight_eventual r hc A R β hβ
    obtain ⟨q,hq⟩ := exists_nat_gt (C*(R:ℝ))
    refine ⟨max N (max q J),fun n hnn D a ha => ?_⟩
    have hNn : N ≤ n := (le_max_left _ _).trans hnn
    have hqn : q ≤ n := ((le_max_left _ _).trans (le_max_right N _)).trans hnn
    have hjn : J ≤ n := ((le_max_right _ _).trans (le_max_right N _)).trans hnn
    have hnr : C*(R:ℝ) ≤ (n:ℝ) := hq.le.trans (by exact_mod_cast hqn)
    have hW : r A R n D ≤ weight r hc β n D := hN n hNn D
    let b : ι→ℝ := fun i => (weight r hc i n D : ℝ)*val a i
    have hm (j : ℕ) : (∑ i∈A,t i^j*b i) = L (fun i => t i^j*(weight r hc i n D : ℝ)) a := by
      rw [L_sum,ha.1]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [b]
      ring
    let S := ∑ j∈Finset.range (n+1), |L (fun i => t i ^ j * (weight r hc i n D : ℝ)) a|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsmall : (∑ j∈Finset.range J, |∑ i∈A,t i^j*b i|) ≤ S := by
      simp_rw [hm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
    have hMr := (hM b).trans (mul_le_mul_of_nonneg_left hsmall hC.le)
    have hAbs : |b β| = (weight r hc β n D : ℝ)*|val a β| := by
      dsimp [b]
      rw [abs_mul,abs_of_nonneg (by positivity)]
    rw [hAbs] at hMr
    have hRr : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
    have hcoeff : (1:ℝ) ≤ (R:ℝ)*|val a β| := by
      have hh := (div_le_iff₀ hRr).mp (ha.2 _ hb).1
      simpa [mul_comm] using hh
    have hW' : (weight r hc β n D : ℝ) ≤ C*(R:ℝ)*S := by
      have H1 := mul_le_mul_of_nonneg_left hcoeff (show 0 ≤ (weight r hc β n D : ℝ) by positivity)
      have H2 := mul_le_mul_of_nonneg_left hMr hRr.le
      linarith only [H1,H2]
    have hrr : (r A R n D : ℝ) ≤ (n:ℝ)*S :=
      ((by exact_mod_cast hW : (r A R n D : ℝ) ≤ (weight r hc β n D : ℝ)).trans hW').trans
        (mul_le_mul_of_nonneg_right hnr hS)
    unfold selector
    change (r A R n D : ℝ)+2 ≤ 2 + _ + (n:ℝ)*S
    linarith [show 0 ≤ (((Finset.range (n+1)).sup (fun R => r ∅ R n D):ℕ):ℝ) by positivity]
  · have e : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst A
    refine ⟨R,fun n hn D a ha => ?_⟩
    have hr : r ∅ R n D ≤ (Finset.range (n+1)).sup (fun R => r ∅ R n D) :=
      Finset.le_sup (f:=fun R => r ∅ R n D) (Finset.mem_range.mpr (by omega : R < n+1))
    have HH : (r ∅ R n D : ℝ) ≤ (((Finset.range (n+1)).sup (fun R => r ∅ R n D):ℕ):ℝ) := by exact_mod_cast hr
    unfold selector
    have hS : 0 ≤ ∑ j ∈ Finset.range (n+1), |L (fun i => t i ^ j * (weight r hc i n D : ℝ)) a| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
end
end Mykh
