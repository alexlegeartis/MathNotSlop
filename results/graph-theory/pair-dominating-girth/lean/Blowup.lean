import Lists
namespace PDG
open Finset

lemma N_ge_M {k h:ℕ} (hh:0<h):M k h≤N k h:=by
  unfold N
  have H:(M k h).choose (k^0)=M k h:=by simp
  calc
    M k h=(M k h).choose (k^0):=H.symm
    _≤∏j∈range h,(M k h).choose (k^j):=Finset.single_le_prod'
      (fun j hj=>Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt (Nat.choose_pos (pow_le_M (Finset.mem_range.mp hj).le))))
      (Finset.mem_range.mpr hh)

lemma N_ge_k {k h:ℕ} (hh:0<h):k≤N k h:=by
  calc
    k=k^1:=by simp
    _≤M k h:=pow_le_M hh
    _≤N k h:=N_ge_M hh

lemma N_pos {k h:ℕ} (hh:0<h):0<N k h:=by
  exact lt_of_lt_of_le (show 0<M k h from lt_of_lt_of_le (by simp : 0<k^0)
    (pow_le_M (Nat.zero_le h))) (N_ge_M hh)

def pullback {V W:Type} (R:V→V→Prop) (f:W→V):W→W→Prop:=fun x y=>R (f x) (f y)

lemma pullback_dom {V W:Type} {R:V→V→Prop} {f:W→V} {k:ℕ}
    (H:SmallDom R k) (hs:Function.Surjective f):SmallDom (pullback R f) k:=by
  classical
  intro X hx hX
  obtain ⟨v,hv⟩:=H (X.image f) (hx.image f) (Finset.card_image_le.trans hX)
  obtain ⟨u,hu⟩:=hs v
  exact ⟨u,fun x hx=>by dsimp [pullback];rw [hu];exact hv (f x) (Finset.mem_image_of_mem f hx)⟩

lemma pullback_girth {V W:Type} {R:V→V→Prop} {f:W→V} {h:ℕ}
    (H:NoShortWalk R h):NoShortWalk (pullback R f) h:=by
  intro n hn hnh C
  obtain ⟨u,g,hg0,hgn,hg⟩:=C
  exact H n hn hnh ⟨f u,f∘g,congrArg f hg0,congrArg f hgn,hg⟩

/-- The nonempty independent blow-up is any surjection onto the original vertex set. -/
theorem lower_at_size {k h n:ℕ} (hk:2≤k) (hh:3≤h) (hn:N k h≤n):
    ∃ R:Fin n→Fin n→Prop,Loopless R ∧ Oriented R ∧ Sk R k ∧ LargeGirth R h:=by
  classical
  let E:Vertex k h≃Fin (N k h):=Fintype.equivFinOfCardEq (card_vertex k h)
  have P:0<N k h:=N_pos (by omega)
  let proj:Fin n→Vertex k h:=fun i=>E.symm ⟨i.val%N k h,Nat.mod_lt _ P⟩
  have hproj:Function.Surjective proj:=by
    intro v
    refine ⟨⟨(E v).val,(E v).isLt.trans_le hn⟩,?_⟩
    dsimp [proj]
    have X:(⟨(E v).val % N k h,Nat.mod_lt _ P⟩:Fin (N k h))=E v:=
      Fin.ext (Nat.mod_eq_of_lt (E v).isLt)
    rw [X]
    simp
  let R:=pullback arc proj
  have Hwalk:NoShortWalk R h:=pullback_girth (lists_girth (by omega))
  have Hdom:SmallDom R k:=pullback_dom (lists_dom hk (by omega)) hproj
  have L:Loopless R:=no_walk_loopless (by omega) Hwalk
  exact ⟨R,L,no_walk_oriented (by omega) Hwalk,small_sk _ (by omega) Hdom L,
    girth_iff_no_walk.mpr Hwalk⟩

end PDG
