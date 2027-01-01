import Words
import Invert
import PolyApprox

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι : Type*} [LinearOrder ι]
def mask (A : Finset ι) (D : ℕ) (c : Words ι) : Words ι :=
  fun d β v => if letters β v=A ∧ d<D then c d β v else 0

lemma mobius_add (A : Finset ι) (g h : E ι→ℝ) (a : E ι) :
    mobius (fun x => g x+h x) A a = mobius g A a+mobius h A a := by
  simp only [mobius,mul_add,Finset.sum_add_distrib]
lemma mobius_finsetSum {κ : Type*} (A : Finset ι) (s : Finset κ)
    (F : κ→E ι→ℝ) (a : E ι) :
    mobius (fun x => ∑ i∈s,F i x) A a = ∑ i∈s,mobius (F i) A a := by
  simp only [mobius,Finset.mul_sum]
  exact Finset.sum_comm
lemma mobius_const (A : Finset ι) (z : ℝ) (a : E ι) :
    mobius (fun _ => z) A a = (if (∅ : Finset ι)=A then 1 else 0)*z := by
  unfold mobius
  rw [← Finset.sum_mul]
  congr 1
  simpa using cancel_words A ∅ (Finset.empty_subset _)
lemma mobius_mon (A : Finset ι) {d : ℕ} (β : ι) (v : Fin d→Iic β) (z : ℝ)
    (hC : letters β v⊆A) (a : E ι) :
    mobius (fun x => z*mon β v x) A a =
      (if letters β v=A then z else 0)*mon β v a := by
  classical
  unfold mobius
  simp_rw [mon_trunc]
  calc
    _ = ∑ B∈A.powerset,(if letters β v⊆B then (-1:ℝ)^(A.card-B.card) else 0)*(z*mon β v a) := by
      apply Finset.sum_congr rfl
      intro B hB
      split_ifs <;> ring
    _ = _ := by
      rw [← Finset.sum_mul,cancel_words A _ hC]
      split_ifs <;> ring

lemma mobius_polyA (A : Finset ι) (hne : A≠∅) (D : ℕ) (c0 : ℝ) (c : Words ι)
    (a : E ι) (ha : A⊆support a) :
    mobius (polyA A D c0 c) A a = ∑ d∈Finset.range D, HPoly d (mask A D c d) a := by
  classical
  unfold polyA
  rw [mobius_add,mobius_const,if_neg (fun h => hne h.symm),zero_mul,zero_add,mobius_finsetSum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← sumA_supported A d (mask A D c d) (fun β v h => by simp [mask,h]) a ha]
  unfold sumA
  rw [mobius_finsetSum]
  apply Finset.sum_congr rfl
  intro β hb
  rw [mobius_finsetSum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [mobius_mon A β v _ (letters_subset hb hv)]
  simp [mask,Finset.mem_range.mp hd]

lemma boxes_eventual (A : Finset ι) (a : E ι) :
    ∀ᶠ n : ℕ in atTop, ∀ i : A, |coord A a i| ≤ (n:ℝ)+1 := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ i : A, |coord A a i|)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro i
  have H := Finset.single_le_sum (f:=fun i : A => |coord A a i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have H' : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem local_supported (prior : WeierstrassInput ι) (f : E ι→ℝ) (hf : localBaire f) (A : Finset ι) :
    ∃ (deg : ℕ→ℕ) (c : ℕ→Words ι),
      (∀ n d β v, letters β v ≠ A → c n d β v=0) ∧
      (∀ n d, deg n ≤ d → ∀ β v, c n d β v=0) ∧
      ∀ a : E ι, A⊆support a →
        Tendsto (fun n => ∑ d∈Finset.range (deg n),HPoly d (c n d) a)
          atTop (𝓝 (mobius f A a - if A=∅ then f 0 else 0)) := by
  classical
  by_cases he : A=∅
  · subst A
    refine ⟨fun _ => 0,fun _ _ _ _ => 0,by simp,by simp,fun a _ => ?_⟩
    simp [mobius,trunc_empty]
  obtain ⟨g,hg,hlim⟩ := hf A
  have hprior : ∀ n : ℕ, ∃ D c0 c, ∀ x : A→ℝ, (∀ i, |x i| ≤ (n:ℝ)+1) →
      |polyA A D c0 c (embed A x)-g n x| ≤ (1:ℝ)/((n:ℝ)+1) :=
    fun n => prior A (g n) (hg n) ((n:ℝ)+1) ((1:ℝ)/((n:ℝ)+1)) (by positivity) (by positivity)
  choose D c0 c hC using hprior
  let q : ℕ→E ι→ℝ := fun n => polyA A (D n) (c0 n) (c n)
  refine ⟨D,fun n => mask A (D n) (c n),fun n d β v h => by simp [mask,h],
    fun n d h β v => by simp [mask,not_lt.mpr h],fun a ha => ?_⟩
  have hB (B : Finset ι) (hb : B⊆A) : Tendsto (fun n => q n (trunc B a)) atTop (𝓝 (f (trunc B a))) := by
    let x := coord A (trunc B a)
    have H : embed A x = trunc B a := by
      letI : DecidableEq ι := Classical.decEq ι
      apply embed_coord_eq
      rw [support_trunc]
      exact (Finset.inter_subset_right).trans hb
    have hg' := hlim x
    change Tendsto (fun n => g n x) atTop (𝓝 (f (embed A x))) at hg'
    rw [H] at hg'
    have hbound : ∀ᶠ n in atTop,
        ‖q n (trunc B a)-g n x‖ ≤ (1:ℝ)/((n:ℝ)+1) := by
      filter_upwards [boxes_eventual A (trunc B a)] with n hn
      have hh := hC n x hn
      rw [H] at hh
      simpa only [Real.norm_eq_abs,q] using hh
    have h0 := squeeze_zero_norm' hbound (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have hf' := h0.add hg'
    simpa only [sub_add_cancel,zero_add] using hf'
  have hM : Tendsto (fun n => mobius (q n) A a) atTop (𝓝 (mobius f A a)) := by
    unfold mobius
    exact tendsto_finsetSum _ (fun B hB' => (hB B (Finset.mem_powerset.mp hB')).const_mul _)
  have hh (n : ℕ) : mobius (q n) A a =
    ∑ d∈Finset.range (D n),HPoly d (mask A (D n) (c n) d) a :=
    mobius_polyA A he _ _ _ a ha
  simpa only [if_neg he,sub_zero] using hM.congr hh
end
end Mykh
