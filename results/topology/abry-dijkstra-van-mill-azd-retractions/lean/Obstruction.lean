import Sequence

open Set Filter TopologicalSpace
open scoped Topology
namespace ADM
universe u
variable {X : Type u} [TopologicalSpace X]

namespace Escape

/-- The clopen-convergent sequence remains discrete in the original topology.
At p the original open U works. At a sequence point, first use the complement
of a clopen p-neighborhood to remove the tail, then the complement of a
finite clopen union to remove all unwanted early points. -/
lemma isolated (e : Escape X) (hsep : ClopenSeparated X) (z : X) (hz : z ∈ e.A) :
    ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ ∀ y ∈ e.A, y ∈ W → y = z := by
  classical
  change z ∈ insert e.p (range e.points) at hz
  rcases hz with rfl|⟨k,rfl⟩
  · refine ⟨e.U,e.open_U,e.p_in_U,?_⟩
    intro y hy hyU
    change y ∈ insert e.p (range e.points) at hy
    rcases hy with heq|⟨n,rfl⟩
    · exact heq
    · exact False.elim (e.outside n hyU)
  · obtain ⟨D,hD,hpD,hkD⟩ := hsep e.p (e.points k) (e.p_ne_points k)
    obtain ⟨N,hN⟩ := e.eventual_clopen D hD hpD
    let S := ((Finset.range N).image e.points).erase (e.points k)
    have hkS : e.points k ∉ S := Finset.notMem_erase _ _
    obtain ⟨C,hC,hSC,hkC⟩ := finite_clopen_sep hsep S (e.points k) hkS
    refine ⟨Dᶜ ∩ Cᶜ,(hD.compl.inter hC.compl).isOpen,⟨hkD,hkC⟩,?_⟩
    intro y hy hyW
    change y ∈ insert e.p (range e.points) at hy
    rcases hy with rfl|⟨n,rfl⟩
    · exact False.elim (hyW.1 hpD)
    · by_cases heq : e.points n = e.points k
      · exact heq
      · by_cases hn : N ≤ n
        · exact False.elim (hyW.1 (hN n hn))
        · have hs : e.points n ∈ S := Finset.mem_erase.mpr
            ⟨heq,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (lt_of_not_ge hn),rfl⟩⟩
          exact False.elim (hyW.2 (hSC hs))

/-- The actual subspace topology of A is discrete. -/
lemma A_discrete (e : Escape X) (hsep : ClopenSeparated X) : DiscreteTopology e.A := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  obtain ⟨W,hW,hzW,hiso⟩ := e.isolated hsep z.1 z.2
  have he : (Subtype.val : e.A → X) ⁻¹' W = {z} := by
    ext y
    simp only [mem_preimage,mem_singleton_iff]
    exact ⟨fun hy => Subtype.ext (hiso y.1 y.2 hy),fun hy => hy.symm ▸ hzW⟩
  rw [←he]
  exact hW.preimage continuous_subtype_val

/-- No clopen p-neighborhood can avoid every sequence point. -/
lemma no_clopen_avoids (e : Escape X) (D : Set X) (hD : IsClopen D) (hpD : e.p ∈ D)
    (havoid : ∀ n : ℕ, e.points n ∉ D) : False := by
  obtain ⟨N,hN⟩ := e.eventual_clopen D hD hpD
  exact havoid N (hN N le_rfl)

/-- A retraction would supply such a forbidden clopen p-neighborhood, namely
the inverse image of the singleton of p in the discrete subspace A. -/
lemma A_notRetract (e : Escape X) (hsep : ClopenSeparated X) : ¬ IsRetract e.A := by
  rintro ⟨r,hr,hfix⟩
  letI : DiscreteTopology e.A := e.A_discrete hsep
  let pA : e.A := ⟨e.p,e.p_mem⟩
  let D : Set X := r ⁻¹' ({pA} : Set e.A)
  have hclopen : IsClopen ({pA} : Set e.A) := ⟨isClosed_discrete _,isOpen_discrete _⟩
  have hD : IsClopen D := hclopen.preimage hr
  have hpD : e.p ∈ D := mem_singleton_iff.mpr (hfix pA)
  apply e.no_clopen_avoids D hD hpD
  intro n hn
  let qA : e.A := ⟨e.points n,e.points_mem n⟩
  have hrp : r (e.points n) = pA := mem_singleton_iff.mp hn
  have hrq : r (e.points n) = qA := hfix qA
  have he : e.points n = e.p := congrArg Subtype.val (hrq.symm.trans hrp)
  exact e.p_ne_points n he.symm

/-- The countable set of escaping points is closed (it is A \ U) and is
not a C-set, although adjoining p gives the C-set A. This also explains
precisely how the universal obstruction is related to Lipham's separate question. -/
lemma tail_eq_diff (e : Escape X) : range e.points = e.A \ e.U := by
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨e.points_mem n,e.outside n⟩
  · rintro ⟨hy,hyU⟩
    change y ∈ insert e.p (range e.points) at hy
    rcases hy with rfl|h
    · exact False.elim (hyU e.p_in_U)
    · exact h

lemma tail_not_cset (e : Escape X) : ¬ IsCSet (range e.points) := by
  intro h
  have hp : e.p ∉ range e.points := by
    rintro ⟨n,hn⟩
    exact e.p_ne_points n hn.symm
  obtain ⟨D,hD,hsub,hpD⟩ := h e.p hp
  apply e.no_clopen_avoids Dᶜ hD.compl hpD
  intro n hn
  exact hn (hsub (mem_range_self n))

end Escape

/-- Main novel theorem from the note, for arbitrary first-countable,
clopen-separated topological spaces, without separability or metrizability. -/
theorem discrete_obstruction [FirstCountableTopology X] (hsep : ClopenSeparated X)
    (h : ¬ IsAZD X) :
    ∃ A : Set X, A.Countable ∧ A.Infinite ∧ IsCSet A ∧ DiscreteTopology A ∧ ¬ IsRetract A := by
  obtain ⟨e⟩ := exists_escape h
  exact ⟨e.A,e.A_countable,e.A_infinite hsep,e.A_isCSet hsep,e.A_discrete hsep,e.A_notRetract hsep⟩

/-- The new direction of Question 5.3, proved for every first-countable space. -/
theorem classes_imply_AZD [FirstCountableTopology X] (h : RetractClasses X) : IsAZD X := by
  by_contra hn
  obtain ⟨A,hcnt,hinf,hC,hdis,hnot⟩ := discrete_obstruction (classes_imply_separated h) hn
  exact hnot ((h A hinf.nonempty).mp hC)

#print axioms Escape.A_discrete
#print axioms Escape.A_notRetract
#print axioms Escape.tail_not_cset
#print axioms discrete_obstruction
#print axioms classes_imply_AZD
end ADM
