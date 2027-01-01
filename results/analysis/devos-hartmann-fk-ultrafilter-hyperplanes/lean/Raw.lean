import Density
import Binary
import FKModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
open Filter Set Metric Topology Finset
namespace FKHyper
noncomputable section
abbrev Seq := ℕ → ℂ

def rawLin : Bounded →ₗ[ℂ] Seq where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma raw_inj : Function.Injective rawLin := by
  intro f g h
  ext n
  exact congrFun h n

def BddSeq (x : Seq) : Prop := ∃ C : ℝ, ∀ n, ‖x n‖≤C

def finiteSeq (x : Seq) : Prop := ∀ᶠ n in atTop, x n=0

def UniformNear (x y : Seq) (ε : ℝ) : Prop := ∃ δ < ε, ∀ n, ‖y n-x n‖≤δ

lemma raw_bounded (f : Bounded) : BddSeq (rawLin f) := ⟨‖f‖,f.norm_coe_le_norm⟩

lemma raw_surj_bounded {x : Seq} (h : BddSeq x) : ∃ f : Bounded, rawLin f=x := by
  obtain ⟨C,hC⟩ := h
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x C hC,rfl⟩

lemma bounded_convergent {x : Seq} {z : ℂ} (h : Tendsto x atTop (𝓝 z)) : BddSeq x := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h 1 zero_lt_one
  let C := (∑ i ∈ range N, ‖x i‖)+‖z‖+1
  have hn : 0≤∑ i ∈ range N, ‖x i‖ := sum_nonneg fun _ _=> norm_nonneg _
  refine ⟨C,?_⟩
  intro n
  by_cases hn' : n<N
  · have H := single_le_sum (f:=fun i=>‖x i‖) (fun i _ => norm_nonneg _) (mem_range.mpr hn')
    dsimp [C]
    linarith [norm_nonneg z]
  · have hd := hN n (not_lt.mp hn')
    rw [dist_eq_norm] at hd
    have H := norm_add_le (x n-z) z
    rw [sub_add_cancel] at H
    dsimp [C]
    linarith

def toRaw (i j : ℕ) : hyper i j →ₗ[ℂ] Seq := rawLin.comp (hyper i j).subtype

def rawHyper (i j : ℕ) : Submodule ℂ Seq := LinearMap.range (toRaw i j)

lemma toRaw_inj i j : Function.Injective (toRaw i j) := by
  intro x y h
  apply Subtype.ext
  exact raw_inj h

def rawEquiv (i j : ℕ) : hyper i j ≃ₗ[ℂ] rawHyper i j := LinearEquiv.ofInjective (toRaw i j) (toRaw_inj i j)

lemma rawHyper_bk (i j : ℕ) : HasBK (rawHyper i j) :=
  bk_from_equiv (rawEquiv i j) (fun n => hyper_eval_cont i j n)

lemma rawHyper_fk (i j : ℕ) : HasFK (rawHyper i j) := (rawHyper_bk i j).toFK

lemma rawHyper_mem (i j : ℕ) (f : Bounded) : rawLin f∈rawHyper i j ↔ f∈hyper i j := by
  constructor
  · rintro ⟨g,hg⟩
    have he : g.val=f := raw_inj hg
    exact he ▸ g.property
  · intro h
    exact ⟨⟨f,h⟩,rfl⟩

lemma rawHyper_bounded (i j : ℕ) {x : Seq} (h : x∈rawHyper i j) : BddSeq x := by
  obtain ⟨g,rfl⟩ := h
  exact raw_bounded g.val

lemma rawHyper_proper (i j : ℕ) (hij : i≠j) : ∃ x : Seq, BddSeq x ∧ x∉rawHyper i j := by
  refine ⟨rawLin (indicator i),raw_bounded _,?_⟩
  rw [rawHyper_mem]
  intro h
  have H : gap i j (indicator i)=0 := h
  rw [gap_indicator i j hij] at H
  exact one_ne_zero H

lemma rawHyper_convergent (i j : ℕ) {x : Seq} {z : ℂ} (h : Tendsto x atTop (𝓝 z)) : x∈rawHyper i j := by
  obtain ⟨f,hf⟩ := raw_surj_bounded (bounded_convergent h)
  rw [← hf,rawHyper_mem]
  apply hyper_convergent i j f z
  change Tendsto (rawLin f) atTop (𝓝 z)
  rwa [hf]

lemma rawHyper_finite (i j : ℕ) {x : Seq} (h : finiteSeq x) : x∈rawHyper i j :=
  rawHyper_convergent i j (tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm))

def pairEnumerate (n : ℕ) : PairIndex :=
  if h : n.unpair.1<n.unpair.2 then ⟨n.unpair,h⟩ else ⟨(0,1),by decide⟩
lemma pairEnumerate_surj : Function.Surjective pairEnumerate := by
  intro p
  refine ⟨Nat.pair p.val.1 p.val.2,?_⟩
  apply Subtype.ext
  simp [pairEnumerate,p.property]

def rawFamily (n : ℕ) : Submodule ℂ Seq := rawHyper (pairEnumerate n).val.1 (pairEnumerate n).val.2

lemma close_raw (f g : Bounded) : ∀ n, ‖rawLin g n-rawLin f n‖≤dist g f := by
  intro n
  change ‖g n-f n‖≤dist g f
  rw [← BoundedContinuousFunction.sub_apply,dist_eq_norm]
  exact (g-f).norm_coe_le_norm n

/-- The literal countable family of proper FK (indeed BK) subspaces of
complex sequences, with all convergent sequences and dense in the sup norm. -/
theorem conjecture1_counterexample :
    ∃ F : ℕ → Submodule ℂ Seq,
      (∀ n, HasFK (F n) ∧ (∀ x z, Tendsto x atTop (𝓝 z) → x∈F n) ∧
        (∀ x∈F n, BddSeq x) ∧ (∃ x : Seq,BddSeq x ∧ x∉F n)) ∧
      (∀ x : Seq, BddSeq x → ∀ ε>0, ∃ n y, y∈F n ∧ UniformNear x y ε) := by
  refine ⟨rawFamily,?_,?_⟩
  · intro n
    exact ⟨rawHyper_fk _ _,fun _ _ h => rawHyper_convergent _ _ h,fun _ h => rawHyper_bounded _ _ h,
      rawHyper_proper _ _ (pairEnumerate n).property.ne⟩
  · intro x hx ε hε
    obtain ⟨f,hf⟩ := raw_surj_bounded hx
    obtain ⟨i,j,hij,hclose⟩ := close_chars f hε
    let p : PairIndex := ⟨(i,j),hij⟩
    obtain ⟨n,hn⟩ := pairEnumerate_surj p
    let g := correction f i j
    have hg : g∈hyper i j := correction_mem f hij.ne
    have H : rawLin g∈rawFamily n := by
      rw [rawFamily,hn]
      exact (rawHyper_mem i j g).2 hg
    refine ⟨n,rawLin g,H,dist g f,(correction_dist f i j).trans_lt hclose,?_⟩
    intro n
    rw [← hf]
    exact close_raw f g n

/-- Raw complex-valued binary sequence. -/
def rawBit (x : Bits) : Seq := fun n => valBit (x n)
lemma rawBit_eq (x : Bits) : rawBit x=rawLin (binary x) := rfl

def rawSlice (E : Submodule ℂ Seq) : Set Bits := {x | rawBit x∈E}

lemma rawSlice_hyper (i j : ℕ) : rawSlice (rawHyper i j)=slice i j := by
  ext x
  change rawBit x∈rawHyper i j ↔ binary x∈hyper i j
  rw [rawBit_eq,rawHyper_mem]

/-- The complex FK counterexample to the second original conjecture. The
category is the product Cantor category; the historical binary-expansion
interpretation is transferred separately. -/
theorem conjecture2_counterexample :
    ∃ E : Submodule ℂ Seq, HasFK E ∧ (∀ x,finiteSeq x→x∈E) ∧
      (∀ x∈E,BddSeq x) ∧ (∃ x : Seq,BddSeq x ∧ x∉E) ∧ ¬ IsMeagre (rawSlice E) := by
  refine ⟨rawHyper 0 1,rawHyper_fk _ _,fun _ h => rawHyper_finite _ _ h,
    fun _ h => rawHyper_bounded _ _ h,rawHyper_proper _ _ (by decide),?_⟩
  rw [rawSlice_hyper]
  exact slice_nonmeagre _ _ (by decide)

end
end FKHyper
