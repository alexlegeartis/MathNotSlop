import Base
import Mathlib.Logic.Equiv.Fin.Basic
namespace PDG
open Finset

/-- A nonempty set of at most m vertices is covered by a length-m tuple,
allowing repetitions for padding. -/
lemma tuple_cover {V:Type} {X:Finset V} (hx:X.Nonempty) {m:ℕ} (hm:X.card≤m):
    ∃ f:Fin m→V, ∀ v∈X,∃ i,f i=v:=by
  classical
  obtain ⟨x,hx⟩:=hx
  let E:X≃Fin X.card:=X.equivFin
  let f:Fin m→V:=fun i=>if hi:i.val<X.card then (E.symm ⟨i.val,hi⟩).val else x
  refine ⟨f,fun v hv=>?_⟩
  refine ⟨⟨(E ⟨v,hv⟩).val,(E ⟨v,hv⟩).isLt.trans_le hm⟩,?_⟩
  dsimp [f]
  simp [(E ⟨v,hv⟩).isLt]

lemma tuple_power {V:Type} {R:V→V→Prop} {k:ℕ} (hk:0<k) (H:SmallDom R k) (r:ℕ):
    ∀ f:Fin (k^r)→V,∃u,∀i,Walk R r u (f i):=by
  classical
  induction r with
  | zero=>
    intro f
    let i0:Fin (k^0):=⟨0,by simp⟩
    refine ⟨f i0,fun i=>?_⟩
    have I:i=i0:=by
      apply Fin.ext
      change i.val=0
      have H:i.val<1:=by simpa using i.isLt
      omega
    rw [I]
    exact walk_zero R _
  | succ r ih=>
    intro f
    let E:(Fin (k^r)×Fin k)≃Fin (k^(r+1)):=finProdFinEquiv.trans (finCongr (Nat.pow_succ k r).symm)
    have P:∀ i:Fin k,∃ v:V,∀j:Fin (k^r),Walk R r v (f (E (j,i))):=
      fun i=>ih (fun j=>f (E (j,i)))
    choose v hv using P
    let X:Finset V:=Finset.univ.image v
    have Xnon:X.Nonempty:=⟨v ⟨0,hk⟩,Finset.mem_image_of_mem _ (mem_univ _)⟩
    have Xcard:X.card≤k:=Finset.card_image_le.trans (by simp)
    obtain ⟨u,hu⟩:=H X Xnon Xcard
    refine ⟨u,fun t=>?_⟩
    let j:= (E.symm t).1
    let i:= (E.symm t).2
    have L: R u (v i):=hu _ (Finset.mem_image_of_mem _ (mem_univ _))
    have J: E (j,i)=t:=E.apply_symm_apply t
    have W:=walk_append (walk_one L) (hv i j)
    rw [J,Nat.add_comm] at W
    exact W

theorem power_dom {V:Type} {R:V→V→Prop} {k:ℕ} (hk:0<k) (H:SmallDom R k) (r:ℕ):
    SmallDom (Walk R r) (k^r):=by
  intro X hx hX
  obtain ⟨f,hf⟩:=tuple_cover hx hX
  obtain ⟨u,hu⟩:=tuple_power hk H r f
  refine ⟨u,fun v hv=>?_⟩
  obtain ⟨i,hi⟩:=hf v hv
  rw [←hi]
  exact hu i

lemma power_oriented {V:Type} {R:V→V→Prop} {r:ℕ} (hr:0<r)
    (H:NoShortWalk R (2*r)):Oriented (Walk R r):=by
  intro u v huv hvu
  have W:Closed R (r+r):=⟨u,walk_append huv hvu⟩
  exact H _ (by omega) (by omega) W

lemma power_loopless {V:Type} {R:V→V→Prop} {r:ℕ} (hr:0<r)
    (H:NoShortWalk R (2*r)):Loopless (Walk R r):=by
  intro u hu
  exact H r hr (by omega) ⟨u,hu⟩

end PDG
