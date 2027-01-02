import Shift
open Set TopologicalSpace Topology Function
namespace FGP
noncomputable section
variable {K : Type*} (f : K→K)
def back (hf : Function.Surjective f) (x : K) : K := (hf x).choose
lemma back_ok (hf : Function.Surjective f) (x : K) : f (back f hf x)=x := (hf x).choose_spec
def hist (hf : Function.Surjective f) (x : K) : ℤ→K
  | .ofNat n => (f^[n]) x
  | .negSucc n => ((back f hf)^[n+1]) x
@[simp] lemma hist_zero (hf : Function.Surjective f) (x : K) : hist f hf x 0=x := rfl
lemma hist_full (hf : Function.Surjective f) (x : K) : FullOrbit f (hist f hf x) := by
  intro j; cases j with
  | ofNat n => change f ((f^[n]) x) = (f^[n+1]) x; exact (Function.iterate_succ_apply' f n x).symm
  | negSucc n => cases n with
    | zero => change f (back f hf x)=x; exact back_ok f hf x
    | succ n =>
      have H : Int.negSucc (n+1)+1=Int.negSucc n := by omega
      rw [H]; change f (((back f hf)^[n+1+1]) x)=((back f hf)^[n+1]) x
      rw [Function.iterate_succ_apply']; exact back_ok f hf _
lemma hist_iter (b : ℤ→K) (hb : FullOrbit f b) (j : ℤ) (n : ℕ) : (f^[n]) (b j)=b (j+n) := by
  induction n with
  | zero=>simp
  | succ n ih=> rw [Function.iterate_succ_apply',ih,hb]; congr 1; omega
lemma window_bound (I : Finset ℤ) : ∃ N : ℕ, ∀ j∈I, -(N:ℤ)≤j ∧ j≤N := by
  refine ⟨I.sup Int.natAbs,?_⟩
  intro j hj
  have H := Finset.le_sup (f:=Int.natAbs) hj
  exact ⟨by omega,by omega⟩
variable [TopologicalSpace K] (d : ℕ→K)
/-- The dense sample segments approximate any genuine history in every product cylinder. -/
lemma history_mem (hf : Continuous f) (hd : DenseRange d) (b : ℤ→K) (hb : FullOrbit f b) :
    (fun j=>Sum.inl (b j) : Seq K)∈orbitClosure f d := by
  apply mem_closure_iff.mpr
  intro O hO hOb
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hO (fun j=>Sum.inl (b j)) hOb
  obtain ⟨N,hN⟩ := window_bound I
  let P : Set K := ⋂ j∈(I : Set ℤ), (fun x => Sum.inl ((f^[(j+(N:ℤ)).toNat]) x)) ⁻¹' V j
  have hP : IsOpen P := I.finite_toSet.isOpen_biInter (fun j hj=>(hV j hj).1.preimage (continuous_inl.comp (hf.iterate _)))
  have hp : b (-(N:ℤ))∈P := by
    apply mem_iInter₂.mpr
    intro j hj
    have hbnd := hN j hj
    change Sum.inl ((f^[(j+(N:ℤ)).toNat]) (b (-(N:ℤ)))) ∈ V j
    rw [hist_iter f b hb]
    have he : -(N:ℤ)+((j+(N:ℤ)).toNat:ℤ)=j := by omega
    rw [he]; exact (hV j hj).2
  obtain ⟨a,ha⟩ := hd.exists_mem_open hP ⟨b (-(N:ℤ)),hp⟩
  let n := max a N
  obtain ⟨h,hh⟩ := z_sample f d n a (by dsimp [n]; omega)
  refine ⟨rot (h+N) (z f d),hsub ?_,⟨h+N,rfl⟩⟩
  intro j hj
  have hbnd := hN j hj
  have ha' := mem_iInter₂.mp ha j hj
  let k := (j+(N:ℤ)).toNat
  have hk : k<2*n+1 := by dsimp [k,n]; omega
  have hval := hh k (by simpa using hk)
  have he : (segment f (d a) (2*n+1))[k]'(by simpa using hk) = Sum.inl ((f^[k]) (d a)) := by
    have H := segment_get f (d a) hk
    rw [List.getElem?_eq_getElem (by simpa using hk)] at H
    exact Option.some.inj H
  change z f d (j+(h+N))∈V j
  have H : j+(h+N)=h+(k:ℤ) := by dsimp [k]; omega
  rw [H,hval,he]
  exact ha'
lemma background_nonempty (hf : Continuous f) (hd : DenseRange d) (hs : Function.Surjective f) : (B f d).Nonempty := by
  let b:=hist f hs (d 0)
  refine ⟨⟨fun j=>Sum.inl (b j), history_mem f d hf hd b (hist_full f hs _)⟩,?_⟩
  intro j; simp [mark]
def coord (b : B f d) : K := Sum.elim id (fun _=>d 0) (b.val.val 0)
lemma coord_cont : Continuous (coord f d) := by
  exact (continuous_id.sumElim continuous_const).comp ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val))
lemma coord_surj (hf : Continuous f) (hd : DenseRange d) (hs : Function.Surjective f) : Function.Surjective (coord f d) := by
  intro x
  let b := hist f hs x
  refine ⟨⟨⟨fun j=>Sum.inl (b j),history_mem f d hf hd b (hist_full f hs _)⟩,?_⟩,?_⟩
  · intro j; simp [mark]
  · rfl
variable [CompactSpace K] [T2Space K]
lemma coord_comm (hf : Continuous f) (b : B f d) :
    coord f d ⟨sys f d b.val,(B_preserve f d b.val).mpr b.property⟩=f (coord f d b) := by
  have H := allowedY f d hf b.val 0
  have h0 := b.property 0; have h1 := b.property 1
  change b.val.val 0≠mark at h0
  change b.val.val 1≠mark at h1
  change allowed f (b.val.val 0) (b.val.val 1) at H
  change (Sum.elim id (fun _=>d 0) (b.val.val 1)) = f (Sum.elim id (fun _=>d 0) (b.val.val 0))
  cases e0 : b.val.val 0 with
  | inl x =>
    cases e1 : b.val.val 1 with
    | inl y => simp [e0,e1,allowed] at H ⊢; exact H.symm
    | inr v => cases v; exact (h1 e1).elim
  | inr v => cases v; exact (h0 e0).elim
end
end FGP
