import GraphApprox
import Graphs
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Topology
open scoped Classical
namespace Mykh
noncomputable section
variable {ι : Type*}
def modelG (A : Finset ι) (d : ℕ) (w : ι → ℝ) (γ : ι → Fin d → ι)
    (p : (ι → ι → ℝ) × (ι → ℝ)) :=
  ∑ i ∈ A, p.2 i*w i * ∏ j, ∑ k ∈ A, p.2 k * p.1 k (γ i j)
lemma model_cont (A : Finset ι) (d : ℕ) (w : ι → ℝ) (γ : ι → Fin d → ι) :
    Continuous (modelG A d w γ) := by
  unfold modelG
  apply continuous_finsetSum
  intro i _
  refine (((continuous_apply i).comp continuous_snd).mul continuous_const).mul ?_
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro k _
  exact ((continuous_apply k).comp continuous_snd).mul
    ((continuous_apply (γ i j)).comp ((continuous_apply k).comp continuous_fst))
lemma graph_uniform (t : ι → ℝ) (ht : Function.Injective t)
    (hb : ∀ i, t i ∈ Ioo (0:ℝ) 1) (d : ℕ) (w : ι → ℝ) (γ : ι → Fin d → ι)
    (A : Finset ι) (R : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a ∈ ann A R, |graphM t m d w γ a - graph d w γ a| < ε := by
  let T := fun m i j => kern m (t i) (t j)
  let I := fun i j : ι => if i=j then (1:ℝ) else 0
  have hT : Tendsto T atTop (𝓝 I) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    by_cases h : i=j
    · subst j; simp [T,I,kern]
    have e := sub_ne_zero.mpr (ht.ne h)
    have u : |t i-t j| < 1 := abs_lt.mpr ⟨by linarith [(hb i).1,(hb j).2],
      by linarith [(hb j).1,(hb i).2]⟩
    have v : (t i-t j)^2 < 1 := by nlinarith [sq_abs (t i-t j),mul_pos (sub_pos.mpr u) (add_pos_of_nonneg_of_pos (abs_nonneg (t i-t j)) zero_lt_one)]
    simp only [I,if_neg h,T,kern]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith [sq_pos_of_ne_zero e])
  let K := univ.pi (fun _ : ι => Icc (-(R:ℝ)) (R:ℝ))
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let F := modelG A d w γ
  have cf : Continuous F := model_cont _ _ _ _
  let N := {z : (ι → ι → ℝ) × (ι → ℝ) | |F z - F (I,z.2)| < ε}
  have hn : IsOpen N := isOpen_lt (cf.sub (cf.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have sub : ({I} : Set (ι → ι → ℝ)) ×ˢ K ⊆ N := by
    rintro ⟨p,b⟩ ⟨hp,_⟩
    change p = I at hp
    simp [N,hp,he]
  obtain ⟨U,V,ou,_,hu,hv,box⟩ := generalized_tube_lemma isCompact_singleton hk hn sub
  filter_upwards [hT.eventually (ou.mem_nhds (hu (mem_singleton I)))] with m hm
  intro a ha
  have out (i : ι) (hi : i ∉ A) : val a i = 0 := by
    rw [← ha.1] at hi
    simpa [support,val,Finsupp.mem_support_iff] using hi
  have hval : val a ∈ K := by
    intro i _
    by_cases hi : i ∈ A
    · exact abs_le.mp (ha.2 i hi).2
    · rw [out i hi]; exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  have hv0 : |F (T m,val a)-F (I,val a)| < ε := box ⟨hm,hv hval⟩
  have id (i : ι) : (∑ k ∈ A, val a k * I k i) = val a i := by
    simp only [I,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · rfl
    · exact (out _ ‹_›).symm
  simp only [F,modelG,id,T] at hv0
  simpa only [graphM,graph,L_sum,ha.1] using hv0
end
end Mykh
