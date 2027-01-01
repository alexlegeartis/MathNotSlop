import RealVariant
import UniqueBits
open Filter Set Topology
namespace FKHyper
noncomputable section

/-- All actual binary-valued sequences, with their inherited product topology. -/
def N0 (K : Type) [Zero K] [One K] := {x : ℕ→K | ∀ n : ℕ,x n=0 ∨ x n=1}

def bitMap {K : Type} [Zero K] [One K] (x : Bits) : N0 K :=
  ⟨fun n=>if x n then 1 else 0,fun n=>by cases h : x n <;> simp [h]⟩

lemma bitMap_bijective (K : Type) [DivisionRing K] :
    Function.Bijective (bitMap (K:=K)) := by
  constructor
  · intro x y he
    funext n
    have H := congrFun (congrArg Subtype.val he) n
    change (if x n then (1:K) else 0)=(if y n then 1 else 0) at H
    cases ex:x n <;> cases ey:y n <;> simp_all
  · intro y
    classical
    refine ⟨fun n => decide (y.val n=1),?_⟩
    apply Subtype.ext
    funext n
    change (if decide (y.val n=1) then (1:K) else 0)=y.val n
    rcases y.property n with h|h <;> simp [h]

def bitHomeo (K : Type) [DivisionRing K]
    [TopologicalSpace K] [T2Space K] : Bits ≃ₜ N0 K := by
  let e := Equiv.ofBijective (bitMap (K:=K)) (bitMap_bijective K)
  apply Continuous.homeoOfEquivCompactToT2 (f:=e)
  change Continuous (bitMap (K:=K))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f:=fun b : Bool => if b then (1:K) else 0)).comp
    (continuous_apply n (A:=fun _ : ℕ=>Bool))

lemma bitHomeo_apply (K : Type) [DivisionRing K]
    [TopologicalSpace K] [T2Space K] (x : Bits) :
    (bitHomeo K x).val = (fun n=>if x n then (1:K) else 0) := rfl

lemma bitHomeo_meagre_iff (K : Type) [DivisionRing K]
    [TopologicalSpace K] [T2Space K] (S : Set (N0 K)) :
    IsMeagre ((bitHomeo K) ⁻¹' S) ↔ IsMeagre S := by
  let E := bitHomeo K
  constructor
  · intro h
    have H := h.preimage_of_isOpenMap E.symm.continuous E.symm.isOpenMap
    simpa [E,Set.preimage_preimage] using H
  · intro h
    exact h.preimage_of_isOpenMap E.continuous E.isOpenMap

lemma bitHomeo_baire_iff (K : Type) [DivisionRing K]
    [TopologicalSpace K] [T2Space K] (S : Set (N0 K)) :
    BaireMeasurableSet ((bitHomeo K) ⁻¹' S) ↔ BaireMeasurableSet S := by
  let E := bitHomeo K
  constructor
  · intro h
    have H := h.preimage E.symm.continuous E.symm.isOpenMap
    simpa [E,Set.preimage_preimage] using H
  · intro h
    exact h.preimage E.continuous E.isOpenMap

def productSlice (E : Submodule ℂ Seq) : Set (N0 ℂ) := {x | x.val∈E}
def realProductSlice (E : Submodule ℝ RSeq) : Set (N0 ℝ) := {x | x.val∈E}

lemma complex_slice_eq (E : Submodule ℂ Seq) :
    rawSlice E=(bitHomeo ℂ) ⁻¹' productSlice E := by
  ext x
  change rawBit x∈E ↔ (bitHomeo ℂ x).val∈E
  rw [bitHomeo_apply]
  rfl

lemma real_slice_eq (E : Submodule ℝ RSeq) :
    realSlice E=(bitHomeo ℝ) ⁻¹' realProductSlice E := by
  ext x
  change realBit x∈E ↔ (bitHomeo ℝ x).val∈E
  rw [bitHomeo_apply]
  rfl

lemma complex_slice_meagre (E : Submodule ℂ Seq) :
    IsMeagre (rawSlice E) ↔ IsMeagre (productSlice E) :=
  by rw [complex_slice_eq]; exact bitHomeo_meagre_iff ℂ _

lemma complex_slice_baire (E : Submodule ℂ Seq) :
    BaireMeasurableSet (rawSlice E) ↔ BaireMeasurableSet (productSlice E) :=
  by rw [complex_slice_eq]; exact bitHomeo_baire_iff ℂ _

lemma real_slice_meagre (E : Submodule ℝ RSeq) :
    IsMeagre (realSlice E) ↔ IsMeagre (realProductSlice E) :=
  by rw [real_slice_eq]; exact bitHomeo_meagre_iff ℝ _

theorem real_literal_counterexample :
    ∃ E : Submodule ℝ RSeq, HasRealFK E ∧
      (∀ x, (∀ᶠ n in atTop, x n=0)→x∈E) ∧ (∀ x∈E,RBdd x) ∧
      (∃ x : RSeq,RBdd x ∧ x∉E) ∧ ¬ IsMeagre (realProductSlice E) := by
  obtain ⟨E,hf,hfin,hbdd,hproper,hn,_⟩ := real_counterexample
  exact ⟨E,hf,hfin,hbdd,hproper,fun h => hn ((real_slice_meagre E).2 h)⟩

theorem complex_literal_counterexample :
    ∃ E : Submodule ℂ Seq, HasFK E ∧
      (∀ x, finiteSeq x→x∈E) ∧ (∀ x∈E,BddSeq x) ∧
      (∃ x : Seq,BddSeq x ∧ x∉E) ∧ ¬ IsMeagre (productSlice E) := by
  obtain ⟨E,hf,hfin,hbdd,hproper,hn⟩ := conjecture2_counterexample
  exact ⟨E,hf,hfin,hbdd,hproper,fun h=>hn ((complex_slice_meagre E).2 h)⟩

theorem repaired_literal (bk : BKInclusion) (E : Submodule ℂ Seq)
    (hf : HasFK E) (hE : ∀ x,finiteSeq x→x∈E)
    (hb : BaireMeasurableSet (productSlice E)) (hn : ¬IsMeagre (productSlice E)) :
    ∀ x, BddSeq x → x∈E :=
  repaired_conjecture bk E hf hE ((complex_slice_baire E).2 hb)
    (fun h => hn ((complex_slice_meagre E).1 h))

theorem repaired_iff (bk : BKInclusion) (E : Submodule ℂ Seq)
    (hf : HasFK E) (hE : ∀ x,finiteSeq x→x∈E) :
    (∀ x,BddSeq x→x∈E) ↔ BaireMeasurableSet (productSlice E) ∧ ¬IsMeagre (productSlice E) := by
  constructor
  · intro h
    have H : rawSlice E=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact h (rawBit x) (raw_bounded (binary x))
    exact ⟨(complex_slice_baire E).1 (by rw [H]; exact isOpen_univ.baireMeasurableSet),
      fun hn => not_isMeagre_of_isOpen (X:=Bits) isOpen_univ Set.univ_nonempty
        (by rw [← H]; exact (complex_slice_meagre E).2 hn)⟩
  · rintro ⟨hb,hn⟩
    exact repaired_literal bk E hf hE hb hn

theorem conjecture1_literal :
    ∃ F : ℕ→Submodule ℂ Seq,
      (∀ n, HasFK (F n) ∧ (∀ x,finiteSeq x→x∈F n) ∧
        (∀ x∈F n,BddSeq x) ∧ (∃ x,BddSeq x ∧ x∉F n)) ∧
      (∀ x,BddSeq x→∀ ε>0, ∃ n y,y∈F n ∧ UniformNear x y ε) := by
  obtain ⟨F,hF,hd⟩ := conjecture1_counterexample
  refine ⟨F,fun n => ?_,hd⟩
  obtain ⟨hf,hc,hbdd,hproper⟩ := hF n
  exact ⟨hf,fun x he=>hc x 0 (tendsto_const_nhds.congr' (he.mono fun _ h=>h.symm)),hbdd,hproper⟩

end
end FKHyper
