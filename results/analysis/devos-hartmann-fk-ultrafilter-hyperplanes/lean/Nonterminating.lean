import Raw
import Cylinder
open Filter Set Topology Finset
namespace FKHyper
noncomputable section

def eventuallyZero : Set Bits := {x | ∀ᶠ n in atTop, x n=false}

lemma singleton_bit_meagre (x : Bits) : IsMeagre ({x}:Set Bits) := by
  apply IsNowhereDense.isMeagre
  change interior (closure ({x}:Set Bits)) = ∅
  rw [closure_singleton]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hz' : z=x := Set.mem_singleton_iff.mp (interior_subset hz)
  subst z
  obtain ⟨N,hN⟩ := prefix_in_open isOpen_interior hz
  let y : Bits := fun i => if i=N then !(x i) else x i
  have hy : y∈interior ({x}:Set Bits) := hN _ (by intro i hi; simp [y,hi.ne])
  have he : y=x := Set.mem_singleton_iff.mp (interior_subset hy)
  have heN := congrFun he N
  simp [y] at heN

def padBit (N : ℕ) (u : Fin N→Bool) : Bits :=
  fun i => if h : i<N then u ⟨i,h⟩ else false

lemma eventuallyZero_subset : eventuallyZero ⊆ ⋃ N : ℕ, Set.range (padBit N) := by
  intro x hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 hx
  refine Set.mem_iUnion.mpr ⟨N,⟨fun i=>x i,?_⟩⟩
  ext i
  by_cases hi : i<N
  · simp [padBit,hi]
  · simp [padBit,hi,hN _ (le_of_not_gt hi)]

lemma eventuallyZero_meagre : IsMeagre eventuallyZero := by
  apply IsMeagre.mono eventuallyZero_subset
  apply isMeagre_iUnion
  intro N
  rw [Set.range_eq_iUnion]
  exact isMeagre_iUnion (fun u => singleton_bit_meagre (padBit N u))

lemma binaryReal_positive {x : Bits} (hx : x∉eventuallyZero) : 0<binaryReal x := by
  have H : ∃ n, x n=true := by
    by_contra! h
    apply hx
    exact Eventually.of_forall (fun n => by cases h' : x n <;> simp_all)
  obtain ⟨n,hn⟩ := H
  let d : ℕ→Fin 2 := fun i=>if x i then 1 else 0
  have hle : Real.ofDigitsTerm d n ≤ Real.ofDigits d := by
    exact Real.summable_ofDigitsTerm.le_tsum n (fun i _ => Real.ofDigitsTerm_nonneg)
  have hp : 0<Real.ofDigitsTerm d n := by simp [Real.ofDigitsTerm,d,hn]
  exact hp.trans_le hle

lemma real_nonmeagre {D : Set Bits} (hn : ¬ IsMeagre D) :
    ¬ IsMeagre (binaryReal '' (D \ eventuallyZero)) := by
  intro hm
  have H := binaryReal_pull hm
  have hs : D \ eventuallyZero ⊆ binaryReal ⁻¹' (binaryReal '' (D \ eventuallyZero)) :=
    subset_preimage_image _ _
  have K := (H.mono hs).union eventuallyZero_meagre
  apply hn
  apply K.mono
  intro x hx
  by_cases h : x∈eventuallyZero
  · exact Or.inr h
  · exact Or.inl ⟨hx,h⟩

lemma real_nonterminating_range (D : Set Bits) :
    binaryReal '' (D \ eventuallyZero) ⊆ Ioc (0:ℝ) 1 := by
  rintro r ⟨x,hx,rfl⟩
  exact ⟨binaryReal_positive hx.2,Real.ofDigits_le_one _⟩

/-- Literal category test of the 1978 paper via nonterminating binary expansions. -/
theorem conjecture2_real_category :
    ∃ E : Submodule ℂ Seq, HasFK E ∧ (∀ x,finiteSeq x→x∈E) ∧
      (∀ x∈E,BddSeq x) ∧ (∃ x : Seq,BddSeq x ∧ x∉E) ∧
      ¬ IsMeagre (binaryReal '' (rawSlice E \ eventuallyZero)) ∧
      binaryReal '' (rawSlice E \ eventuallyZero) ⊆ Ioc (0:ℝ) 1 := by
  obtain ⟨E,hf,hfin,hbdd,hproper,hn⟩ := conjecture2_counterexample
  exact ⟨E,hf,hfin,hbdd,hproper,real_nonmeagre hn,real_nonterminating_range _⟩

end
end FKHyper
