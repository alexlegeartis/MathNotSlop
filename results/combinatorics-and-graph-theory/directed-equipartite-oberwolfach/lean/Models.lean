import Affine
import Enc
import Table
import Slope
import Mathlib.Logic.Equiv.Prod
namespace Oberwolfach

def mulIndex (a t:ℕ) [NeZero t] : Fin a×ZMod t ≃ Fin (a*t) :=
  (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv t).toEquiv.symm).trans finProdFinEquiv

def sumIndex (a h t:ℕ) [NeZero t] :
    ((Fin a⊕Fin (h-1))×ZMod t) ≃ Fin (a*t)⊕Fin ((h-1)*t) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (mulIndex a t) (mulIndex (h-1) t))

lemma localE_missing {U W F:Type*} (x y:(U⊕W)×F) :
    localE x.1 y.1 ↔ missing x y := by
  rcases x with ⟨x,c⟩; rcases y with ⟨y,d⟩
  cases x <;> cases y <;> simp [localE,ordinary,missing]

lemma localS_incl {U W I J F:Type*} (i:I⊕J) (x:(U⊕W)×F) :
    localS i x.1 ↔ inclSupport i x := by
  rcases x with ⟨x,c⟩; cases i <;> cases x <;> simp [localS,ordinary,inclSupport]

lemma localKey_lt {a h t:ℕ} (ht:0<t) (ha:a<t) (u:Fin a⊕Fin h) : localKey u<t := by
  cases u with
  | inl i=> have H:=i.isLt; change i.val+1<t; omega
  | inr i=> exact ht

lemma localKey_ne {a h:ℕ} {u v:Fin a⊕Fin h} (he:localE u v) : localKey u≠localKey v := by
  apply local_ne he.1
  cases u <;> cases v <;> simp_all [localE,ordinary]

noncomputable def localLift {a h t b:ℕ} [Fact t.Prime]
    (P:Phases (Fin a⊕Fin h) (Fin a⊕Fin (h-1)) b localE localS)
    (hb:0<b) (hb':b≤t) (hpar:t%2=b%2) (ha:a<t) :
    Design ((Fin a⊕Fin h)×ZMod t) (Fin (a*t)⊕Fin ((h-1)*t)) t missing inclSupport := by
  let k := (t-b)/2
  have heq : b+2*k=t := by dsimp [k]; omega
  let P' : Phases (Fin a⊕Fin h) (Fin a⊕Fin (h-1)) t localE localS :=
    heq ▸ extendWord P hb local_symm k
  let A (u:Fin a⊕Fin h):ZMod t := slopeA t (localKey u)
  let B (u:Fin a⊕Fin h):ZMod t := slopeB t (localKey u)
  have hc : ∀u:Fin a⊕Fin h, localKey u<t :=
    localKey_lt (Fact.out : t.Prime).pos ha
  have D := affine P' A B (fun u=>slope_ne (hc u)) (fun u v h=>slope_det (hc u) (hc v) (localKey_ne h))
  let q := sumIndex a h t
  apply convert (relabel D (Equiv.refl _) q)
  · intro x y; exact localE_missing x y
  · intro i x
    obtain ⟨i',rfl⟩ := q.surjective i
    rw [q.symm_apply_apply]
    have H := localS_incl i'.1 x
    rcases i' with ⟨i',c⟩
    cases i' <;> rcases x with ⟨x',r⟩ <;> cases x' <;> simp [q,sumIndex,Equiv.sumProdDistrib,localS,ordinary,inclSupport]

noncomputable def asZ {n t:ℕ} [NeZero t] (h:Complete n t t) :
    Design (Fin n×ZMod t) (Fin ((n-1)*t)) t equip full := by
  let e := Equiv.prodCongr (Equiv.refl (Fin n)) (ZMod.finEquiv t).toEquiv
  apply convert (relabel (Classical.choice h) e (Equiv.refl _))
  · intro x y; simp [equip,e]
  · intro i x; trivial

noncomputable def fromZ {n t:ℕ} [NeZero t]
    (D:Design (Fin n×ZMod t) (Fin ((n-1)*t)) t equip full) : Complete n t t := by
  let e := Equiv.prodCongr (Equiv.refl (Fin n)) (ZMod.finEquiv t).toEquiv.symm
  refine ⟨convert (relabel D e (Equiv.refl _)) ?_ ?_⟩
  · intro x y; simp [equip,e]
  · intro i x; trivial

noncomputable def asSum {a h t:ℕ} [NeZero t] (hh:1≤h) (H:Complete (a+h) t t) :
    Design ((Fin a⊕Fin h)×ZMod t) (Fin (a*t)⊕Fin ((h-1)*t)) t equip full := by
  let e := Equiv.prodCongr (finSumFinEquiv (m:=a) (n:=h)).symm (Equiv.refl (ZMod t))
  have hk : (a+h-1)*t = a*t+(h-1)*t := by rw [show a+h-1=a+(h-1) by omega,Nat.add_mul]
  let q : Fin ((a+h-1)*t) ≃ Fin (a*t)⊕Fin ((h-1)*t) := (finCongr hk).trans finSumFinEquiv.symm
  apply convert (relabel (asZ H) e q)
  · intro x y; change finSumFinEquiv x.1≠finSumFinEquiv y.1 ↔ x.1≠y.1
    simp
  · intro i x; trivial

noncomputable def fromAssembled {u a h t:ℕ} [NeZero t] (hh:1≤h)
    (D:Design (((Fin u×Fin a)⊕Fin h)×ZMod t) ((Fin u×Fin (a*t))⊕Fin ((h-1)*t)) t equip full) :
    Complete (u*a+h) t t := by
  let e0 : (Fin u×Fin a)⊕Fin h ≃ Fin (u*a+h) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let e := Equiv.prodCongr e0 (ZMod.finEquiv t).toEquiv.symm
  have hk : u*(a*t)+(h-1)*t = (u*a+h-1)*t := by
    rw [show u*a+h-1=u*a+(h-1) by omega,Nat.add_mul,Nat.mul_assoc]
  let q : (Fin u×Fin (a*t))⊕Fin ((h-1)*t) ≃ Fin ((u*a+h-1)*t) :=
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr hk)
  refine ⟨convert (relabel D e q) ?_ ?_⟩
  · intro x y; change e0.symm x.1≠e0.symm y.1 ↔ x.1≠y.1; simp
  · intro i x; trivial

noncomputable def fromLocal {a h t:ℕ} [NeZero t] (hh:1≤h)
    (D:Design ((Fin a⊕Fin h)×ZMod t) (Fin (a*t)⊕Fin ((h-1)*t)) t equip full) :
    Complete (a+h) t t := by
  let e := Equiv.prodCongr (finSumFinEquiv (m:=a) (n:=h)) (ZMod.finEquiv t).toEquiv.symm
  have hk : a*t+(h-1)*t=(a+h-1)*t := by rw [show a+h-1=a+(h-1) by omega,Nat.add_mul]
  let q : Fin (a*t)⊕Fin ((h-1)*t) ≃ Fin ((a+h-1)*t) := finSumFinEquiv.trans (finCongr hk)
  refine ⟨convert (relabel D e q) ?_ ?_⟩
  · intro x y; change finSumFinEquiv.symm x.1≠finSumFinEquiv.symm y.1 ↔ x.1≠y.1; simp
  · intro i x; trivial

end Oberwolfach
