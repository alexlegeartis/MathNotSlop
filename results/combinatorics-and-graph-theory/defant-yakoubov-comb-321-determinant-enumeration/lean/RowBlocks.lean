import TwoRow
import BlockAux
import Mathlib.Logic.Equiv.Fin.Basic

namespace DY
open Finset Function
noncomputable section

/-- Lex order on block-index and within-block rank corresponds to
the standard product-to-Fin equivalence. -/
theorem rank_lex {B k:ℕ} (a b:Fin B×Fin k)
    (h:finProdFinEquiv a < finProdFinEquiv b) :
    a.1<b.1 ∨ (a.1=b.1 ∧ a.2<b.2) := by
  change a.2.val+k*a.1.val<b.2.val+k*b.1.val at h
  by_cases hab:a.1<b.1
  · exact Or.inl hab
  · right
    have hae:a.1=b.1:=by
      by_contra hn
      have hb:b.1<a.1:=lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hn)
      have hh:=Nat.mul_le_mul_left k (show b.1.val+1≤a.1.val from hb)
      rw [Nat.mul_add,mul_one] at hh
      have hbl:=b.2.isLt
      omega
    refine ⟨hae,?_⟩
    rw [hae] at h
    change a.2.val<b.2.val
    omega

theorem concat_bound {B L k} (q:ℕ) (S:CombAux.Picks B L k) (p:Fin B×Fin k) :
    CombAux.concat q S p<q+(p.1.val+1)*L := by
  unfold CombAux.concat
  rw [Nat.add_mul,one_mul]
  have h:=((S p.1).val.orderEmbOfFin (S p.1).property p.2).isLt
  omega

theorem concat_low {B L k} (q:ℕ) (S:CombAux.Picks B L k) (p:Fin B×Fin k) :
    q+p.1.val*L≤CombAux.concat q S p:=by unfold CombAux.concat; omega

/-- The synchronized construction uses an arbitrary L and quota
k ≤ L. For the asymptotic choose L=3m, k=2m and q=2L. -/
def blockValues {B L k s} (h:s≥(B+3)*L) (S:CombAux.Picks B L k)
    (j:Fin (B*k)) : Label s := by
  let p:=finProdFinEquiv.symm j
  refine ⟨CombAux.concat 0 S p,?_⟩
  have hb:=concat_bound 0 S p
  have hm:=Nat.mul_le_mul_right L (show p.1.val+1≤B+3 by have hh:=p.1.isLt; omega)
  omega

def blockPositions {B L k s} (h:s≥(B+3)*L) (S:CombAux.Picks B (2*L) k)
    (j:Fin (B*k)) : Label (s*2) := by
  let p:=finProdFinEquiv.symm j
  refine ⟨CombAux.concat (2*L) S p,?_⟩
  have hb:=concat_bound (2*L) S p
  have hm:=Nat.mul_le_mul_right (2*L) (show p.1.val+2≤B+3 by have hh:=p.1.isLt; omega)
  have he:(B+3)*(2*L)=2*((B+3)*L):=by ring
  have hsum:(p.1.val+2)*(2*L)=2*L+(p.1.val+1)*(2*L):=by ring
  rw [hsum,he] at hm
  omega

theorem blockValues_mono {B L k s} (h:s≥(B+3)*L) (S:CombAux.Picks B L k) :
    StrictMono (blockValues h S) := by
  intro i j hij
  change CombAux.concat 0 S (finProdFinEquiv.symm i)<CombAux.concat 0 S (finProdFinEquiv.symm j)
  apply CombAux.concat_lt
  apply rank_lex
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact hij

theorem blockPositions_mono {B L k s} (h:s≥(B+3)*L) (S:CombAux.Picks B (2*L) k) :
    StrictMono (blockPositions h S) := by
  intro i j hij
  change CombAux.concat (2*L) S (finProdFinEquiv.symm i)<CombAux.concat (2*L) S (finProdFinEquiv.symm j)
  apply CombAux.concat_lt
  apply rank_lex
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact hij

theorem block_admissible {B L k s} (h:s≥(B+3)*L) (hk:k≤L)
    (V:CombAux.Picks B L k) (I:CombAux.Picks B (2*L) k) (j:Fin (B*k)) :
    (blockValues h V j).val+j.val+1≤(blockPositions h I j).val ∧
      (blockPositions h I j).val<s+(blockValues h V j).val := by
  let p:=finProdFinEquiv.symm j
  have he:finProdFinEquiv p=j:=finProdFinEquiv.apply_symm_apply _
  have hj:j.val=p.2.val+k*p.1.val:=by
    have hh:=congrArg Fin.val he
    change p.2.val+k*p.1.val=j.val at hh
    exact hh.symm
  have hvb:=concat_bound 0 V p
  have hvl:=concat_low 0 V p
  have hib:=concat_bound (2*L) I p
  have hil:=concat_low (2*L) I p
  have hkl:=Nat.mul_le_mul_left p.1.val hk
  have hp:=p.2.isLt
  have hB:=p.1.isLt
  have hlarge:=Nat.mul_le_mul_right L (show p.1.val+4≤B+3 by omega)
  have hmul:p.1.val*(2*L)=2*(p.1.val*L):=by ring
  have hmul':(p.1.val+1)*(2*L)=2*(p.1.val*L)+2*L:=by ring
  rw [hmul] at hil
  rw [hmul'] at hib
  rw [Nat.add_mul,one_mul] at hvb
  rw [Nat.add_mul] at hlarge
  rw [Nat.mul_comm k] at hj
  change CombAux.concat 0 V p+j.val+1≤CombAux.concat (2*L) I p ∧
    CombAux.concat (2*L) I p<s+CombAux.concat 0 V p
  constructor <;> omega

/-- Construct the two finite sets from monotonically increasing
arrays of values and positions with matching index. -/
def pairOfSeq {s k} (v:Fin k→Label s) (i:Fin k→Label (s*2))
    (hv:StrictMono v) (hi:StrictMono i)
    (hb:∀j,(v j).val+j.val+1≤(i j).val ∧ (i j).val<s+(v j).val) : RowPair s := by
  let d:EqualPair s:=⟨(posSet v,posSet i),by rw [posSet_card hv,posSet_card hi]⟩
  refine ⟨d,?_⟩
  intro j
  let j':Fin k:=Fin.cast (posSet_card hv) j
  have hV:enum (posSet v) j=v j':=by
    have he:=congrFun (posSet_enum hv) j'
    exact he
  have hI:(posSet i).orderEmbOfFin d.prop.symm j=i j':=by
    have he:=congrFun (posSet_enum hi) j'
    exact he
  change (enum (posSet v) j).val+j.val+1≤((posSet i).orderEmbOfFin d.prop.symm j).val ∧
    ((posSet i).orderEmbOfFin d.prop.symm j).val<s+(enum (posSet v) j).val
  rw [hV,hI]
  exact hb j'

theorem orderEmb_same {N k} {S T:Finset (Label N)} (h:S=T) (hs:S.card=k) (ht:T.card=k) :
    S.orderEmbOfFin hs=T.orderEmbOfFin ht := by subst T; rfl

theorem posSet_inj_mono {N k} {v w:Fin k→Label N} (hv:StrictMono v) (hw:StrictMono w)
    (h:posSet v=posSet w) : v=w := by
  rw [←posSet_enum hv,←posSet_enum hw]
  exact congrArg (fun e:Fin k↪o Label N=> (e:Fin k→Label N)) (orderEmb_same h _ _)

def blockPair {s B L k} (h:s≥(B+3)*L) (hk:k≤L)
    (d:CombAux.Picks B L k×CombAux.Picks B (2*L) k) : RowPair s :=
  pairOfSeq (blockValues h d.1) (blockPositions h d.2)
    (blockValues_mono h d.1) (blockPositions_mono h d.2) (block_admissible h hk d.1 d.2)

theorem blockPair_inj {s B L k} (h:s≥(B+3)*L) (hk:k≤L) :
    Injective (blockPair (s:=s) h hk) := by
  intro d e hde
  have hV:posSet (blockValues h d.1)=posSet (blockValues h e.1):=congrArg (fun a:RowPair s=>a.val.val.1) hde
  have hI:posSet (blockPositions h d.2)=posSet (blockPositions h e.2):=congrArg (fun a:RowPair s=>a.val.val.2) hde
  have hv:=posSet_inj_mono (blockValues_mono h d.1) (blockValues_mono h e.1) hV
  have hi:=posSet_inj_mono (blockPositions_mono h d.2) (blockPositions_mono h e.2) hI
  apply Prod.ext
  · apply CombAux.concat_inj (B:=B) (L:=L) (k:=k) 0
    funext p
    have hh:=congrArg Fin.val (congrFun hv (finProdFinEquiv p))
    change CombAux.concat 0 d.1 (finProdFinEquiv.symm (finProdFinEquiv p))=
      CombAux.concat 0 e.1 (finProdFinEquiv.symm (finProdFinEquiv p)) at hh
    simpa using hh
  · apply CombAux.concat_inj (B:=B) (L:=2*L) (k:=k) (2*L)
    funext p
    have hh:=congrArg Fin.val (congrFun hi (finProdFinEquiv p))
    change CombAux.concat (2*L) d.2 (finProdFinEquiv.symm (finProdFinEquiv p))=
      CombAux.concat (2*L) e.2 (finProdFinEquiv.symm (finProdFinEquiv p)) at hh
    simpa using hh

theorem finite_block_lower (s B L k:ℕ) (hs:0<s) (h:s≥(B+3)*L) (hk:k≤L) :
    (L.choose k * (2*L).choose k)^B≤countGood (alphaEdges s 2) := by
  have hd:=Fintype.card_le_of_injective _ (blockPair_inj h hk)
  rw [CombAux.count] at hd
  exact hd.trans (row_count_lower hs)

end
end DY
