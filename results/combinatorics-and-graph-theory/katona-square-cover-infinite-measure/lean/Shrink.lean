import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
open Set Filter Topology
open scoped OnePoint
namespace Katona
noncomputable section
abbrev Bits := ℕ → Bool
abbrev Ambient := ℝ × (ℕ → ℝ)
def scale : OnePoint ℕ → ℝ := OnePoint.rec 0 (fun j : ℕ => 1/((j:ℝ)+1))
@[simp] lemma scale_infty : scale ∞ = 0 := rfl
lemma scale_ct : Continuous scale := (OnePoint.continuous_iff_from_nat _).mpr
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
def pack (p : OnePoint ℕ × Bits) : Ambient :=
  (scale p.1,fun k => scale p.1 * (if p.2 k then 1 else 0))
lemma pack_ct : Continuous pack := by
  apply (scale_ct.comp continuous_fst).prodMk
  apply continuous_pi
  intro k
  exact (scale_ct.comp continuous_fst).mul
    ((continuous_of_discreteTopology (f:=fun b : Bool => if b then (1:ℝ) else 0)).comp
      ((continuous_apply k).comp continuous_snd))
def emb (j : ℕ) (x : Bits) := pack (j,x)
lemma emb_ct (j : ℕ) : Continuous (emb j) :=
  pack_ct.comp (continuous_const.prodMk continuous_id)
lemma tag_pos (j : ℕ) (x : Bits) : 0 < (emb j x).1 := by
  change 0 < 1/((j:ℝ)+1)
  positivity
lemma emb_inj (j : ℕ) : Function.Injective (emb j) := by
  intro x y h
  funext k
  have H := congrArg (fun p : Ambient => p.2 k) h
  have hp := (tag_pos j x).ne'
  change scale j ≠ 0 at hp
  change scale j * (if x k then 1 else 0) = scale j * (if y k then 1 else 0) at H
  cases a : x k <;> cases b : y k <;> simp_all [Ne.symm hp]
lemma tag_eq {i j : ℕ} {x y : Bits} (h : emb i x = emb j y) : i=j := by
  have H := congrArg Prod.fst h
  change 1/((i:ℝ)+1) = 1/((j:ℝ)+1) at H
  simpa [one_div] using H
lemma shrinking {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [T2Space X] [TopologicalSpace Y] (K : ℕ → Set X) (hk : ∀ n, IsCompact (K n))
    (f : OnePoint ℕ × X → Y) (hf : Continuous f) (z : Y) (hz : ∀ x, f (∞,x) = z) :
    IsCompact (insert z (⋃ n : ℕ, (fun x => f (n,x)) '' K n)) := by
  let S : Set (OnePoint ℕ × X) := ⋂ n : ℕ, {p | p.1 ≠ ↑n ∨ p.2 ∈ K n}
  have hs : IsClosed S := by
    apply isClosed_iInter
    intro n
    have ho : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      simpa using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
    exact (ho.preimage continuous_fst).isClosed_compl.union ((hk n).isClosed.preimage continuous_snd)
  have eq : insert z (⋃ n : ℕ, (fun x => f (n,x)) '' K n) = f '' S := by
    ext y
    constructor
    · rintro (rfl|hy)
      · obtain ⟨x⟩ := ‹Nonempty X›
        exact ⟨(∞,x),mem_iInter.mpr (fun n => Or.inl (by simp)),hz x⟩
      · obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hy
        refine ⟨(n,x),mem_iInter.mpr (fun m => ?_),rfl⟩
        by_cases h : n=m
        · subst m; exact Or.inr hx
        · exact Or.inl (fun e => h (OnePoint.coe_injective e))
    · rintro ⟨⟨p,x⟩,hp,rfl⟩
      induction p using OnePoint.rec with
      | infty => exact Or.inl (hz x)
      | coe n => exact Or.inr (mem_iUnion.mpr ⟨n,x,(mem_iInter.mp hp n).resolve_left (not_not.mpr rfl),rfl⟩)
  rw [eq]
  exact hs.isCompact.image hf
def space (K : ℕ → Set Bits) := insert (0:Ambient) (⋃ j, emb j '' K j)
def rel (R : ℕ → Set (Bits × Bits)) := insert ((0,0):Ambient × Ambient)
  (⋃ j, Prod.map (emb j) (emb j) '' R j)
lemma space_compact (K : ℕ → Set Bits) (hk : ∀ n, IsCompact (K n)) : IsCompact (space K) :=
  shrinking K hk pack pack_ct 0 (by intro x; ext <;> simp [pack])
lemma rel_compact (R : ℕ → Set (Bits × Bits)) (hr : ∀ n, IsCompact (R n)) : IsCompact (rel R) := by
  let f := fun p : OnePoint ℕ × (Bits × Bits) => (pack (p.1,p.2.1),pack (p.1,p.2.2))
  have hf : Continuous f := (pack_ct.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (pack_ct.comp (continuous_fst.prodMk continuous_snd.snd))
  exact shrinking R hr f hf (0,0) (by intro x; ext <;> simp [f,pack])
end
end Katona
