import Model

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Rank an injective key map into any linear order. This constructs an
actual permutation of all n indices whose positional comparisons are
precisely comparisons of its keys. -/
def imageKeys {n:ℕ} {K:Type*} [DecidableEq K] (f:Fin n→K):Finset K:=
  Finset.univ.image f

lemma imageKeys_card {n:ℕ} {K:Type*} [DecidableEq K] (f:Fin n→K) (hf:Injective f):
    (imageKeys f).card=n:=by
  unfold imageKeys
  rw [Finset.card_image_of_injective _ hf]
  simp

def keyEquiv {n:ℕ} {K:Type*} [DecidableEq K] (f:Fin n→K) (hf:Injective f):Fin n≃imageKeys f:=
  Equiv.ofBijective (fun v=>⟨f v,Finset.mem_image_of_mem f (Finset.mem_univ v)⟩)
    ⟨(fun a b h=>hf (congrArg Subtype.val h)),fun y=>by
      obtain ⟨v,hv,he⟩:=Finset.mem_image.mp y.property
      exact ⟨v,Subtype.ext he⟩⟩

def rankPerm {n:ℕ} {K:Type*} [LinearOrder K] (f:Fin n→K) (hf:Injective f):Perm n:=
  (keyEquiv f hf).trans ((imageKeys f).orderIsoOfFin (imageKeys_card f hf)).symm.toEquiv

lemma rankPerm_lt {n:ℕ} {K:Type*} [LinearOrder K] (f:Fin n→K) (hf:Injective f)
    (a b:Fin n):rankPerm f hf a<rankPerm f hf b↔f a<f b:=by
  unfold rankPerm
  change ((imageKeys f).orderIsoOfFin (imageKeys_card f hf)).symm (keyEquiv f hf a)<
      ((imageKeys f).orderIsoOfFin (imageKeys_card f hf)).symm (keyEquiv f hf b) ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

end Elizalde
