import Paste
import Mathlib.Logic.Equiv.Fin.Basic
namespace Oberwolfach
open Function
abbrev KClass (u : ℕ) := Fin u × Fin 3
abbrev KBlock (u : ℕ) := KClass u × Fin (2*(u-1))
abbrev KPoint (u : ℕ) := Fin u × Fin 6
structure KirkmanData (u : ℕ) where
  lab : KClass u → Fin (2*(u-1)) → Fin 3 → KPoint u
  distinct : ∀ c b, Injective (fun j => (lab c b j).1)
  omits : ∀ c b j, (lab c b j).1 ≠ c.1
  partition : ∀ (c : KClass u) (x : KPoint u), x.1 ≠ c.1 → ∃! b, ∃ j, lab c b j = x
  pairs : ∀ x y : KPoint u, x.1 ≠ y.1 →
    ∃! q : KBlock u, ∃ j k, lab q.1 q.2 j = x ∧ lab q.1 q.2 k = y

set_option maxHeartbeats 3000000 in
noncomputable def liftFrame {u t : ℕ} (H : KirkmanData u)
    (D : Design (Fin 3 × ZMod t) (Fin (2*t)) t equip full) :
    Design (KPoint u × ZMod t) (Fin u × Fin (6*t)) t frameEdge frameSupport := by
  let e : Fin 3 × Fin (2*t) ≃ Fin (6*t) :=
    finProdFinEquiv.trans (finCongr (by omega))
  let v (q : KBlock u) (x : Fin 3 × ZMod t) := (H.lab q.1 q.2 x.1,x.2)
  let i (q : KBlock u) (k : Fin (2*t)) := (q.1.1,e (q.1.2,k))
  have hv (q) : Injective (v q) := by
    intro x y he
    exact Prod.ext (H.distinct q.1 q.2 (congrArg (fun z : KPoint u × ZMod t => z.1.1) he)) (congrArg (fun z : KPoint u × ZMod t => z.2) he)
  have hi (q) : Injective (i q) := by
    intro k l he
    exact congrArg (fun z : Fin 3 × Fin (2*t) => z.2) (e.injective (congrArg (fun z : Fin u × Fin (6*t) => z.2) he))
  refine paste (fun q => expand D (v q) (i q) (hv q) (hi q)) ?_ ?_ ?_ ?_
  · intro x y
    constructor
    · intro h
      obtain ⟨q,⟨j,k,hj,hk⟩,_⟩ := H.pairs x.1 y.1 h
      refine ⟨q,(j,x.2),(k,y.2),Prod.ext hj rfl,Prod.ext hk rfl,?_⟩
      change j ≠ k
      intro he
      subst k
      exact h (congrArg Prod.fst (hj.symm.trans hk))
    · rintro ⟨q,a,b,rfl,rfl,hab⟩
      exact fun he => hab (H.distinct q.1 q.2 he)
  · intro x y q r hq hr
    obtain ⟨a,b,ha,hb,hab⟩ := hq
    obtain ⟨c,d,hc,hd,_⟩ := hr
    have h : x.1.1 ≠ y.1.1 := by
      rw [← ha,← hb]
      exact fun he => hab (H.distinct q.1 q.2 he)
    obtain ⟨z,_,hz⟩ := H.pairs x.1 y.1 h
    exact (hz q ⟨a.1,b.1,congrArg (fun z : KPoint u × ZMod t => z.1) ha,congrArg (fun z : KPoint u × ZMod t => z.1) hb⟩).trans
      (hz r ⟨c.1,d.1,congrArg (fun z : KPoint u × ZMod t => z.1) hc,congrArg (fun z : KPoint u × ZMod t => z.1) hd⟩).symm
  · intro p x
    constructor
    · intro h
      let a := e.symm p.2
      obtain ⟨b,⟨j,hj⟩,_⟩ := H.partition (p.1,a.1) x.1 h
      exact ⟨((p.1,a.1),b),a.2,(j,x.2),Prod.ext rfl (e.apply_symm_apply p.2),
        Prod.ext hj rfl,trivial⟩
    · rintro ⟨q,k,a,rfl,rfl,_⟩
      exact H.omits q.1 q.2 a.1
  · intro p x q r hq hr
    obtain ⟨k,a,hk,ha,_⟩ := hq
    obtain ⟨l,b,hl,hb,_⟩ := hr
    have he := hk.trans hl.symm
    have hc : q.1 = r.1 := Prod.ext (congrArg (fun z : Fin u × Fin (6*t) => z.1) he)
      (congrArg (fun z : Fin 3 × Fin (2*t) => z.1) (e.injective (congrArg (fun z : Fin u × Fin (6*t) => z.2) he)))
    have hx : x.1.1 ≠ q.1.1 := by rw [← ha]; exact H.omits q.1 q.2 a.1
    obtain ⟨z,_,hz⟩ := H.partition q.1 x.1 hx
    refine Prod.ext hc ((hz q.2 ⟨a.1,congrArg (fun z : KPoint u × ZMod t => z.1) ha⟩).trans (hz r.2 ?_).symm)
    rw [hc]
    exact ⟨b.1,congrArg (fun z : KPoint u × ZMod t => z.1) hb⟩
end Oberwolfach
