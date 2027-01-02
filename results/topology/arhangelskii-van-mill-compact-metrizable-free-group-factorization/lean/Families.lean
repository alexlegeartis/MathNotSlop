import Words
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
open Set TopologicalSpace FreeGroup
namespace AVM
noncomputable section
variable {X : Type*}
/-- Tuples whose word and a negative marker prepended to it are reduced. -/
def Good {n : ℕ} (s : Fin n→Bool) (t : X) : Set (Fin n→X) :=
  (⋂ i : Fin n, ⋂ j : Fin n, {x | j.val=i.val+1 → s i≠s j → x i≠x j}) ∩
    (⋂ i : Fin n, {x | i.val=0 → s i=true → x i≠t})
lemma good_iff {n : ℕ} (s : Fin n→Bool) (t : X) (x : Fin n→X) :
    x∈Good s t ↔ (∀ i j : Fin n, j.val=i.val+1 → s i≠s j → x i≠x j) ∧
        (∀ i : Fin n, i.val=0 → s i=true → x i≠t) := by simp [Good]
lemma marked_reduced {n : ℕ} (s : Fin n→Bool) (t : X) (x : Fin n→X) (hg : x∈Good s t) :
    FreeGroup.IsReduced ((t,false)::letters s x) := by
  obtain ⟨h1,h2⟩ := (good_iff s t x).mp hg
  have hw : FreeGroup.IsReduced (letters s x) := by
    rw [letters,FreeGroup.IsReduced,List.isChain_ofFn]
    intro i hi heq
    by_contra hn
    exact h1 ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl hn heq
  cases n with
  | zero => rw [letters_zero]; exact FreeGroup.IsReduced.singleton
  | succ n =>
    rw [letters_succ,FreeGroup.isReduced_cons_cons]
    refine ⟨?_,?_⟩
    · intro heq
      by_cases hs : s 0=true
      · exact False.elim (h2 0 rfl hs heq.symm)
      · cases hb : s 0 <;> simp_all
    · simpa only [letters_succ] using hw
lemma mark_twice_reduced {n : ℕ} (s : Fin n→Bool) (t c : X) (x : Fin n→X) (hg : x∈Good s t) :
    FreeGroup.IsReduced ((c,false)::(t,false)::letters s x) := by
  rw [FreeGroup.isReduced_cons_cons]
  exact ⟨fun _=>rfl,marked_reduced s t x hg⟩
lemma mark_twice_word [DecidableEq X] {n : ℕ} (s : Fin n→Bool) (t c : X) (x : Fin n→X)
    (hg : x∈Good s t) :
    ((FreeGroup.of c)⁻¹*(FreeGroup.of t)⁻¹*word s x).toWord =
      (c,false)::(t,false)::letters s x := by
  have hc : (FreeGroup.of c)⁻¹=FreeGroup.mk [(c,false)] := rfl
  have ht : (FreeGroup.of t)⁻¹=FreeGroup.mk [(t,false)] := rfl
  rw [hc,ht,word,FreeGroup.mul_mk,FreeGroup.mul_mk,FreeGroup.toWord_mk]
  exact (mark_twice_reduced s t c x hg).reduce_eq
lemma good_open [TopologicalSpace X] [T2Space X] {n : ℕ} (s : Fin n→Bool) (t : X) :
    IsOpen (Good s t) := by
  unfold Good
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    by_cases h : j.val=i.val+1
    · by_cases hs : s i≠s j
      · simpa [h,hs] using isOpen_ne_fun (continuous_apply i : Continuous (fun x : Fin n→X => x i)) (continuous_apply j : Continuous (fun x : Fin n→X => x j))
      · simp [hs]
    · simp [h]
  · apply isOpen_iInter_of_finite; intro i
    by_cases h : i.val=0
    · by_cases hs : s i=true
      · simpa [h,hs] using isOpen_ne_fun (continuous_apply i) (continuous_const : Continuous (fun _ : Fin n→X=>t))
      · simp [hs]
    · simp [h]
variable [MetricSpace X] [CompactSpace X]
/-- A compact cover of the open cancellation-free family, including empty words. -/
lemma good_sigma {n : ℕ} (s : Fin n→Bool) (t : X) : IsSigmaCompact (Good s t) := by
  letI : LocallyCompactSpace (Good s t) := (good_open s t).locallyCompactSpace
  letI : SigmaCompactSpace (Good s t) := inferInstance
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
lemma good_cover [DecidableEq X] (a b : X) (hab : a≠b) (w : FreeGroup X) :
    ∃ (n : ℕ) (s : Fin n→Bool) (x : Fin n→X) (e : Bool),
      x∈Good s (if e then a else b) ∧ word s x=w := by
  let L := w.toWord
  let n := L.length
  let s : Fin n→Bool := fun i=>(L.get i).2
  let x : Fin n→X := fun i=>(L.get i).1
  have he : letters s x=L := by
    unfold letters s x
    exact List.ofFn_get L
  have hr : FreeGroup.IsReduced (letters s x) := by rw [he]; exact FreeGroup.isReduced_toWord
  have H := (List.isChain_ofFn.mp (show (List.ofFn fun i : Fin n=>(x i,s i)).IsChain _ from hr))
  have hword : word s x=w := by rw [word,he]; exact FreeGroup.mk_toWord
  have first : ∀ i j : Fin n, j.val=i.val+1 → s i≠s j → x i≠x j := by
    intro i j hj hs hx
    have hh := H i.val (by omega : i.val+1<n)
    have hJ : (⟨i.val+1,by omega⟩ : Fin n)=j := Fin.ext hj.symm
    rw [hJ] at hh
    exact hs (hh hx)
  by_cases hn : n=0
  · exact ⟨n,s,x,true,(good_iff s _ x).mpr ⟨first,fun i _ _=>False.elim (by omega)⟩,hword⟩
  let i0 : Fin n := ⟨0,by omega⟩
  let e : Bool := if x i0=a then false else true
  have ht : x i0≠(if e then a else b) := by
    by_cases h : x i0=a
    · simp [e,h,hab]
    · simp [e,h]
  refine ⟨n,s,x,e,(good_iff s _ x).mpr ⟨first,?_⟩,hword⟩
  intro i hi _
  have E : i=i0 := Fin.ext hi
  rwa [E]
end
end AVM
