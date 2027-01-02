import Hull
import Mathlib.Order.Zorn
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace Radius269
open Set Complex
open scoped ComplexConjugate Topology
structure Adm (A : Set V) : Prop where
  cl : IsClosed A
  cv : Convex ℝ A
  stable : Stable A
  pair : PairBound A
  seed : atoms ⊆ A
lemma hull_adm {A : Set V} (hs : Stable A) (hp : PairBound A) (hi : atoms ⊆ A) :
    Adm (hull A) :=
  ⟨hull_closed A,hull_convex A,hull_stable hs,hull_pair hp,hi.trans hull_sub⟩
lemma adm_atoms : Adm (hull atoms) := hull_adm atoms_stable atoms_pair Subset.rfl
lemma K_exists : ∃ K : Set V, Maximal Adm K := by
  let S := {A : Set V | Adm A}
  have H : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ B ∈ c, B ⊆ ub := by
    intro c hc hch hn
    have a : ∀ B∈c, Adm B := fun B hb => hc hb
    have st : Stable (⋃₀ c) := stable_sUnion (fun B hb => (a B hb).stable)
    have pb : PairBound (⋃₀ c) := pair_sUnion hch.directedOn (fun B hb => (a B hb).pair)
    obtain ⟨B,hB⟩ := hn
    have i : atoms ⊆ ⋃₀ c := fun x hx => mem_sUnion.mpr ⟨B,hB,(a B hB).seed hx⟩
    exact ⟨hull (⋃₀ c), hull_adm st pb i,fun C hC x hx => hull_sub (mem_sUnion.mpr ⟨C,hC,hx⟩)⟩
  obtain ⟨K,_,hk⟩ := zorn_subset_nonempty S H (hull atoms) adm_atoms
  exact ⟨K,hk⟩
noncomputable def K : Set V := Classical.choose K_exists
lemma K_max : Maximal Adm K := Classical.choose_spec K_exists
lemma K_adm : Adm K := K_max.1
lemma K_e1 : ((1,0) : V) ∈ K := K_adm.seed atom_e1
lemma K_e2 : ((0,1) : V) ∈ K := K_adm.seed atom_e2
lemma K_z : z ∈ K := K_adm.seed atom_z
lemma K_w : w ∈ K := K_adm.seed atom_w
lemma K_nonempty : K.Nonempty := ⟨_,K_e1⟩
lemma K_D_bad : D w ∉ K := fun h => (not_le_of_gt asymmetry) (K_adm.pair z K_z _ h)
lemma K_sq (x : V) (hx : x∈K) : sq x ≤ 1 := (sq_le_form x).trans (K_adm.pair x hx x hx)
lemma K_axis {x : V} (hx : x∈K) (hs : sq x=1) : x.2=0 ∨ x.1=0 :=
  maximal_axes x hs (K_adm.pair x hx _ K_e1) (K_adm.pair x hx _ K_e2) (K_adm.pair x hx x hx)
def inPolar (x : V) : Prop := ∀ y∈K, ‖form x y‖≤1
lemma K_polar (x : V) (hx : x∈K) : inPolar x := K_adm.pair x hx
lemma polar_low (x : V) (hx : inPolar x) (hq : ‖form x x‖≤1) : x∈K := by
  let A := K ∪ orbit x
  have hs : Stable A := stable_union K_adm.stable (orb_stable x)
  have hp : PairBound A := by
    intro a ha b hb
    obtain ⟨h1,h2⟩ := orbit_cross K_adm.stable hx
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact K_adm.pair a ha b hb
    · exact h2 b hb a ha
    · exact h1 a ha b hb
    · exact (orbit_self x a ha b hb).trans hq
  have ha : Adm (hull A) := hull_adm hs hp (K_adm.seed.trans subset_union_left)
  have sub : K ⊆ hull A := subset_union_left.trans hull_sub
  have rev : hull A ⊆ K := K_max.2 ha sub
  exact rev (hull_sub (Or.inr (orbit_mem x)))
lemma polar_full (x : V) (hx : inPolar x) : x∈K := by
  by_cases h : ‖form x x‖ ≤ 1
  · exact polar_low x hx h
  have hq : 1 < ‖form x x‖ := lt_of_not_ge h
  let r := Real.sqrt ‖form x x‖
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2=‖form x x‖ := Real.sq_sqrt (norm_nonneg _)
  have hR : 1 < r := by nlinarith [sq_nonneg (r-1)]
  let c : ℂ := ((1/r:ℝ):ℂ)
  have nc : ‖c‖ = 1/r := by simp [c,hr.le]
  have hc : ‖c‖≤1 := by rw [nc,div_le_iff₀ hr]; linarith
  have hp : inPolar (c • x) := by
    intro y hy
    rw [norm_smul1_form]
    exact (unit_mul_le hc (norm_nonneg _)).trans (hx y hy)
  have he : ‖form (c • x) (c • x)‖ = 1 := by
    rw [norm_smul1_form,norm_smul2_form,nc,← hr2]
    field_simp [hr.ne']
  have hm := polar_low _ hp he.le
  have hh := hx _ hm
  rw [norm_smul2_form,nc,← hr2] at hh
  have E : (1/r)*(r^2)=r := by field_simp [hr.ne']
  rw [E] at hh
  exact False.elim ((not_le_of_gt hR) hh)
lemma polar_eq (x : V) : x∈K ↔ inPolar x := ⟨K_polar x,polar_full x⟩
end Radius269
