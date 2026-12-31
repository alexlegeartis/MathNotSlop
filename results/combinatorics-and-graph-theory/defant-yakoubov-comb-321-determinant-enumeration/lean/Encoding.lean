import Matching

namespace DY
open Finset Function
noncomputable section

abbrev Constraints (N:ℕ) := Label N→Label N→Prop

def Natural {N} (R:Constraints N) : Prop := ∀a b,R a b→a<b
def Respects {N} (R:Constraints N) (p:Perm N) : Prop := ∀a b,R a b→p a<p b
def Good {N} (R:Constraints N) (p:Perm N) : Prop := Avoid321 p ∧ Respects R p
def GoodPerm {N} (R:Constraints N) := {p:Perm N // Good R p}

instance {N} (R:Constraints N) : Finite (GoodPerm R) := Subtype.finite
instance {N} (R:Constraints N) : Fintype (GoodPerm R) := Fintype.ofFinite _

def admissible {N} (R:Constraints N) (W:Finset (Label N)) (i:Fin W.card→Label N) : Prop :=
  StrictMono i ∧ (∀j,i j<enum W j) ∧
  ∀ j a,R a (enum W j)→a∉W→countLE Wᶜ a≤(i j).val-j.val

def PosData {N} (R:Constraints N) (W:Finset (Label N)) := {i:Fin W.card→Label N // admissible R W i}

instance {N} (R:Constraints N) (W:Finset (Label N)) : Finite (PosData R W) := Subtype.finite
instance {N} (R:Constraints N) (W:Finset (Label N)) : Fintype (PosData R W) := Fintype.ofFinite _

theorem data_perm_good {N} (R:Constraints N) (hR:Natural R) (W:Finset (Label N))
    (d:PosData R W) : Good R (posPerm W d.val d.prop.1) := by
  let p:=posPerm W d.val d.prop.1
  have hc:=posPerm_canonical W d.val d.prop.1 d.prop.2.1
  refine ⟨posPerm_avoid W d.val d.prop.1,?_⟩
  intro a b hab
  have hn:=hR a b hab
  by_cases ha:a∈W <;> by_cases hb:b∈W
  · exact posPerm_mono W d.val d.prop.1 a b ha hb hn
  · apply complement_mono p
    · rw [show excedanceValues p=W from hc]
      exact hb
    · exact hn
  · obtain ⟨j,rfl⟩:=enum_surj hb
    rw [posPerm_enum]
    exact (posPerm_compare W d.val d.prop.1 j a ha).2 (d.prop.2.2 _ _ hab ha)
  · exact posPerm_mono_compl W d.val d.prop.1 a b ha hb hn

def decodeData {N} (R:Constraints N) (hR:Natural R) (d:(W:Finset (Label N)) × PosData R W) :
    GoodPerm R :=
  ⟨posPerm d.1 d.2.val d.2.prop.1,data_perm_good R hR d.1 d.2⟩

def encodePos {N} (R:Constraints N) (p:GoodPerm R) :
    PosData R (excedanceValues p.val) := by
  let W:=excedanceValues p.val
  let i:=fun j:Fin W.card=>p.val (enum W j)
  have hi:StrictMono i:=fun j k h=>excedance_mono p.val p.prop.1 (enum_mem W j) ((enum W).strictMono h)
  refine ⟨i,hi,?_,?_⟩
  · intro j
    exact (excedance_iff_pos_lt p.val p.prop.1 _).1 (enum_mem W j)
  · intro j a hrel ha
    have hrec:posPerm W i hi=p.val:=recover_perm p.val p.prop.1
    apply (posPerm_compare W i hi j a ha).1
    rw [hrec]
    exact p.prop.2 _ _ hrel

def encodeData {N} (R:Constraints N) (p:GoodPerm R) :
    (W:Finset (Label N)) × PosData R W :=
  ⟨excedanceValues p.val,encodePos R p⟩

theorem decode_encode {N} (R:Constraints N) (hR:Natural R) (p:GoodPerm R) :
    decodeData R hR (encodeData R p)=p := by
  apply Subtype.ext
  exact recover_perm p.val p.prop.1

theorem pos_sigma_ext {N} (R:Constraints N) {W W':Finset (Label N)}
    {d:PosData R W} {d':PosData R W'} (h:W=W') (hv:HEq d.val d'.val) :
    (⟨W,d⟩ : (V:Finset (Label N)) × PosData R V)=⟨W',d'⟩ := by
  subst W'
  exact congrArg (Sigma.mk W) (Subtype.ext (eq_of_heq hv))

theorem enum_fun_heq {N} (p:Label N→Label N) {W W':Finset (Label N)} (h:W=W') :
    HEq (fun j:Fin W.card=>p (enum W j)) (fun j:Fin W'.card=>p (enum W' j)) := by
  subst W'
  rfl

theorem encode_decode {N} (R:Constraints N) (hR:Natural R)
    (d:(W:Finset (Label N)) × PosData R W) :
    encodeData R (decodeData R hR d)=d := by
  rcases d with ⟨W,d⟩
  let p:=posPerm W d.val d.prop.1
  have hw:excedanceValues p=W:=posPerm_canonical W d.val d.prop.1 d.prop.2.1
  have he:∀ j:Fin W.card,p (enum W j)=d.val j:=posPerm_enum W d.val d.prop.1
  change (⟨excedanceValues p,encodePos R (decodeData R hR ⟨W,d⟩)⟩ :
    (V:Finset (Label N)) × PosData R V)=⟨W,d⟩
  apply pos_sigma_ext R hw
  change HEq (fun j:Fin (excedanceValues p).card=>p (enum (excedanceValues p) j)) d.val
  exact (enum_fun_heq (fun a=>p a) hw).trans (heq_of_eq (funext he))

/-- The bijection giving the general exact count before inserting
the classical bounded-path determinant. -/
def canonicalEquiv {N} (R:Constraints N) (hR:Natural R) :
    GoodPerm R ≃ ((W:Finset (Label N)) × PosData R W) where
  toFun := encodeData R
  invFun := decodeData R hR
  left_inv := decode_encode R hR
  right_inv := encode_decode R hR

def countGood {N} (R:Constraints N) : ℕ := Fintype.card (GoodPerm R)

theorem count_decompose {N} (R:Constraints N) (hR:Natural R) :
    countGood R=∑W:Finset (Label N),Fintype.card (PosData R W) := by
  classical
  rw [countGood,Fintype.card_congr (canonicalEquiv R hR),Fintype.card_sigma]

end
end DY
