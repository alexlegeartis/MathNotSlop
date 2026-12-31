import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic
open Set Function Submodule Finset Cardinal
open scoped Cardinal
namespace Fonf
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

-- The cardinal bound concerns algebraic dimension, not the cardinality of a
-- real-linear span. In particular no regularity of continuum is required.
theorem rank_forbidden_small (A : Set V) (y : V) {c : Cardinal}
    (hA : #(A: Set V)≤ℵ₀) (hlarge : ℵ₀<Module.rank ℝ V)
    (hc : c≤Module.rank ℝ V) (i : c.ord.ToType) (f : Set.Iio i→V) :
    Module.rank ℝ (span ℝ (insert y (A∪range f)))<Module.rank ℝ V := by
  have hcard : #(range f) <Module.rank ℝ V :=
    (Cardinal.mk_range_le (f:=f)).trans_lt ((Cardinal.mk_Iio_toType_ord_lt i).trans_le hc)
  have hu : #(A∪range f : Set V)<Module.rank ℝ V :=
    (Cardinal.mk_union_le A (range f)).trans_lt (Cardinal.add_lt_of_lt hlarge.le (hA.trans_lt hlarge) hcard)
  have hi := (Cardinal.mk_insert_le (s:=A∪range f) (a:=y)).trans_lt (Cardinal.add_one_lt_of_lt hlarge.le hu)
  exact (rank_span_le (R:=ℝ) _).trans_lt hi

theorem spanning_has_outside (S B : Set V) (hS : span ℝ S=⊤)
    (hB : Module.rank ℝ (span ℝ B)<Module.rank ℝ V) : ∃ v∈S,v∉span ℝ B := by
  by_contra! h
  have hh : span ℝ S≤span ℝ B := span_le.mpr h
  rw [hS] at hh
  have he : span ℝ B=⊤ := top_le_iff.mp hh
  rw [he,rank_top] at hB
  exact lt_irrefl _ hB

def select (A : Set V) (y : V) (c : Cardinal) (S : c.ord.ToType→Set V)
    (hA : #A≤ℵ₀) (hlarge : ℵ₀<Module.rank ℝ V) (hc : c≤Module.rank ℝ V)
    (hS : ∀ i,span ℝ (S i)=⊤) (i : c.ord.ToType) : V :=
  Classical.choose (spanning_has_outside (S i)
    (insert y (A∪range (fun j : Set.Iio i=>select A y c S hA hlarge hc hS j.val))) (hS i)
    (rank_forbidden_small A y hA hlarge hc i _))
termination_by i
decreasing_by all_goals exact j.property

theorem select_spec (A : Set V) (y : V) (c : Cardinal) (S : c.ord.ToType→Set V)
    (hA : #A≤ℵ₀) (hlarge : ℵ₀<Module.rank ℝ V) (hc : c≤Module.rank ℝ V)
    (hS : ∀ i,span ℝ (S i)=⊤) (i : c.ord.ToType) :
    select A y c S hA hlarge hc hS i∈S i ∧
    select A y c S hA hlarge hc hS i∉span ℝ
      (insert y (A∪range (fun j : Set.Iio i=>select A y c S hA hlarge hc hS j.val))) := by
  let E := spanning_has_outside (S i)
    (insert y (A∪range (fun j : Set.Iio i=>select A y c S hA hlarge hc hS j.val))) (hS i)
    (rank_forbidden_small A y hA hlarge hc i _)
  have he : select A y c S hA hlarge hc hS i = Classical.choose E := by
    conv_lhs => rw [select]
  exact he.symm ▸ Classical.choose_spec E

-- Finite-dependency lemma for an arbitrary indexed family, with a possibly
-- infinite set A of already available generators.
theorem finite_dependencies {ι : Type} (A : Set V) (f : ι→V) {z : V}
    (hz : z∈span ℝ (A∪range f)) :
    ∃ F : Finset ι,z∈span ℝ (A∪f '' (F:Set ι)) := by
  classical
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with h|⟨i,rfl⟩
    · exact ⟨∅,subset_span (Or.inl h)⟩
    · exact ⟨{i},subset_span (Or.inr ⟨i,by simp,rfl⟩)⟩
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F,hF⟩:=hx
    obtain ⟨G,hG⟩:=hy
    refine ⟨F∪G,Submodule.add_mem _ ?_ ?_⟩
    · exact (span_mono (union_subset_union_right _ (image_mono (by simp : (F:Set ι)⊆(↑(F∪G):Set ι))))) hF
    · exact (span_mono (union_subset_union_right _ (image_mono (by simp : (G:Set ι)⊆(↑(F∪G):Set ι))))) hG
  | smul a x _ hx =>
    obtain ⟨F,hF⟩:=hx
    exact ⟨F,Submodule.smul_mem _ _ hF⟩

theorem avoid_final_span {ι : Type} [LinearOrder ι] (A : Set V) (y : V) (f : ι→V)
    (hy : y∉span ℝ A)
    (havoid : ∀ i,f i∉span ℝ (insert y (A∪range (fun j : Set.Iio i=>f j.val)))) :
    y∉span ℝ (A∪range f) := by
  classical
  intro h
  obtain ⟨F,hF⟩:=finite_dependencies A f h
  have H (F : Finset ι) : y∉span ℝ (A∪f '' (F:Set ι)) := by
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      by_cases hne : F.Nonempty
      · let m:=F.max' hne
        let G:=F.erase m
        have hm : m∈F := Finset.max'_mem F hne
        have hG : G⊂F := Finset.erase_ssubset hm
        have he : A∪f '' (F:Set ι)=insert (f m) (A∪f '' (G:Set ι)) := by
          have h : insert m G=F := Finset.insert_erase hm
          conv_lhs => rw [←h,Finset.coe_insert,Set.image_insert_eq]
          ext z; simp [or_left_comm,or_assoc]
        intro hyF
        rw [he,mem_span_insert] at hyF
        obtain ⟨a,z,hz,hyE⟩:=hyF
        by_cases ha : a=0
        · rw [ha,zero_smul,zero_add] at hyE
          exact ih G hG (hyE.symm ▸ hz)
        · apply havoid m
          let K := span ℝ (insert y (A∪range (fun j : Set.Iio m=>f j.val)))
          have hK : z∈K := by
            apply (span_mono ?_) hz
            intro w hw
            rcases hw with hA|⟨j,hj,rfl⟩
            · exact Or.inr (Or.inl hA)
            · have hje : j≠m := (Finset.mem_erase.mp hj).1
              have hjF : j∈F := (Finset.mem_erase.mp hj).2
              have hjm : j<m := lt_of_le_of_ne (Finset.le_max' F j hjF) hje
              exact Or.inr (Or.inr ⟨⟨j,hjm⟩,rfl⟩)
          have hyK : y∈K := subset_span (Or.inl rfl)
          have hdiff : y-z∈K := Submodule.sub_mem _ hyK hK
          have hzy : y-z=a•f m := by rw [hyE]; abel
          rw [hzy] at hdiff
          have hh := Submodule.smul_mem K a⁻¹ hdiff
          rw [smul_smul,inv_mul_cancel₀ ha,one_smul] at hh
          exact hh
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hy
  exact H F hF

-- One actual algebraic functional cutting out a hyperplane through a
-- support point of every spanning set, while preserving the original span.
theorem simultaneous_hyperplane {ι : Type} (A : Set V) (S : ι→Set V)
    (hA : #A≤ℵ₀) (hlarge : ℵ₀<Module.rank ℝ V)
    (hι : #ι≤Module.rank ℝ V) (hS : ∀ i,span ℝ (S i)=⊤) :
    ∃ l : V→ₗ[ℝ]ℝ,l≠0 ∧ span ℝ A≤LinearMap.ker l ∧
      ∀ i,∃ x∈S i,x∈LinearMap.ker l := by
  let c := #ι
  have hc : c≤Module.rank ℝ V := hι
  obtain ⟨e⟩:=Cardinal.eq.mp (Cardinal.mk_ord_toType c : #c.ord.ToType = #ι)
  have hspA : span ℝ A≠⊤ := by
    intro he
    have hh := rank_span_le (R:=ℝ) A
    rw [he,rank_top] at hh
    exact not_le_of_gt hlarge (hh.trans hA)
  obtain ⟨y,hy⟩:=SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hspA)
  let F (i : c.ord.ToType) := select A y c (S∘e) hA hlarge hc (fun i=>hS (e i)) i
  have hF (i : c.ord.ToType) := select_spec A y c (S∘e) hA hlarge hc (fun i=>hS (e i)) i
  have hex : y∉span ℝ (A∪range F) :=
    avoid_final_span A y F hy.2 (fun i=>(hF i).2)
  obtain ⟨l,hl,hle⟩:=Submodule.exists_le_ker_of_notMem hex
  refine ⟨l,ne_of_apply_ne (· y) (by simpa using hl),(span_mono subset_union_left).trans hle,?_⟩
  intro i
  refine ⟨F (e.symm i),?_,hle (subset_span (Or.inr (mem_range_self _)))⟩
  have hi : F (e.symm i)∈S (e (e.symm i)) := (hF (e.symm i)).1
  simpa using hi

#print axioms simultaneous_hyperplane
end
end Fonf
