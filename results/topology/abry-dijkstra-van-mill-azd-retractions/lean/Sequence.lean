import Base

open Set Filter TopologicalSpace
open scoped Topology
namespace ADM
universe u
variable {X : Type u} [TopologicalSpace X]

lemma notAZD_witness (h : ¬ IsAZD X) :
    ∃ (p : X) (U : Set X), IsOpen U ∧ p ∈ U ∧
      ∀ A : Set X, IsCSet A → A ∈ 𝓝 p → ¬ A ⊆ U := by
  classical
  unfold IsAZD at h
  obtain ⟨p,hp⟩ := not_forall.mp h
  obtain ⟨V,hV⟩ := not_forall.mp hp
  have hVmem : V ∈ 𝓝 p := by
    by_contra hn
    exact hV (fun hh => False.elim (hn hh))
  obtain ⟨U,hUV,hU,hpU⟩ := mem_nhds_iff.mp hVmem
  refine ⟨p,U,hU,hpU,?_⟩
  intro A hA hAN hAU
  exact hV (fun _ => ⟨A,hA,hAN,hAU.trans hUV⟩)

/-- The clopen-convergence condition is precisely the sequence behavior needed.
No claim is made that the escaping sequence converges in the original topology. -/
structure Escape (X : Type u) [TopologicalSpace X] where
  p : X
  U : Set X
  points : ℕ → X
  open_U : IsOpen U
  p_in_U : p ∈ U
  outside : ∀ n : ℕ, points n ∉ U
  eventual_clopen : ∀ D : Set X, IsClopen D → p ∈ D → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → points n ∈ D

/-- Every first-countable non-AZD space produces an escaping sequence,
using the C-hulls of an antitone countable local basis. -/
theorem exists_escape [FirstCountableTopology X] (h : ¬ IsAZD X) : Nonempty (Escape X) := by
  classical
  obtain ⟨p,U,hU,hp,hbad⟩ := notAZD_witness h
  obtain ⟨V,hV⟩ := (𝓝 p).exists_antitone_basis
  have hx : ∀ n : ℕ, ∃ y : X, y ∈ cHull (V n) ∧ y ∉ U := by
    intro n
    have hmem : cHull (V n) ∈ 𝓝 p := mem_of_superset (hV.mem n) (subset_cHull (V n))
    exact not_subset.mp (hbad _ (cHull_isCSet _) hmem)
  choose x hxHull hxOut using hx
  refine ⟨⟨p,U,x,hU,hp,hxOut,?_⟩⟩
  intro D hD hpD
  obtain ⟨N,hN⟩ := hV.mem_iff.mp (hD.isOpen.mem_nhds hpD)
  exact ⟨N,fun n hn => hxHull n D hD ((hV.antitone hn).trans hN)⟩

namespace Escape

def A (e : Escape X) : Set X := insert e.p (range e.points)

lemma p_mem (e : Escape X) : e.p ∈ e.A := mem_insert _ _
lemma points_mem (e : Escape X) (n : ℕ) : e.points n ∈ e.A := mem_insert_of_mem _ (mem_range_self n)
lemma p_ne_points (e : Escape X) (n : ℕ) : e.p ≠ e.points n := by
  intro h
  exact e.outside n (h ▸ e.p_in_U)
lemma A_countable (e : Escape X) : e.A.Countable := (countable_range e.points).insert e.p
lemma A_nonempty (e : Escape X) : e.A.Nonempty := ⟨e.p,e.p_mem⟩

/-- Direct clopen separation: an eventual tail lies in one chosen clopen
neighborhood of p, and a finite union of clopens covers the remaining terms. -/
lemma A_isCSet (e : Escape X) (hsep : ClopenSeparated X) : IsCSet e.A := by
  classical
  intro y hy
  have hpy : e.p ≠ y := by
    intro h; exact hy (h ▸ e.p_mem)
  obtain ⟨D,hD,hpD,hyD⟩ := hsep e.p y hpy
  obtain ⟨N,hN⟩ := e.eventual_clopen D hD hpD
  let S := (Finset.range N).image e.points
  have hyS : y ∉ S := by
    intro h
    obtain ⟨n,hn,heq⟩ := Finset.mem_image.mp h
    exact hy (heq ▸ e.points_mem n)
  obtain ⟨C,hC,hSC,hyC⟩ := finite_clopen_sep hsep S y hyS
  refine ⟨D ∪ C,hD.union hC,?_,?_⟩
  · intro z hz
    change z ∈ insert e.p (range e.points) at hz
    rcases hz with h|⟨n,rfl⟩
    · exact Or.inl (h.symm ▸ hpD)
    · by_cases hn : N ≤ n
      · exact Or.inl (hN n hn)
      · exact Or.inr (hSC (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (lt_of_not_ge hn),rfl⟩))
  · exact fun hz => hz.elim hyD hyC

/-- The range cannot be finite: a clopen separator would exclude every
term from a clopen neighborhood of p, contradicting eventual convergence. -/
lemma A_infinite (e : Escape X) (hsep : ClopenSeparated X) : e.A.Infinite := by
  classical
  change ¬ e.A.Finite
  intro hfin
  let S := hfin.toFinset.erase e.p
  have hpS : e.p ∉ S := Finset.notMem_erase _ _
  have hxS : ∀ n : ℕ, e.points n ∈ S := by
    intro n
    apply Finset.mem_erase.mpr
    exact ⟨(e.p_ne_points n).symm,hfin.mem_toFinset.mpr (e.points_mem n)⟩
  obtain ⟨D,hD,hSD,hpD⟩ := finite_clopen_sep hsep S e.p hpS
  obtain ⟨N,hN⟩ := e.eventual_clopen Dᶜ hD.compl hpD
  exact hN N le_rfl (hSD (hxS N))

#print axioms exists_escape
#print axioms A_isCSet
#print axioms A_infinite
end Escape
end ADM
