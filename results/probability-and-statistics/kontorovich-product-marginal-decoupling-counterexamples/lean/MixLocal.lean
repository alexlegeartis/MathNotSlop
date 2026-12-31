import SourceModel
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

def localTail {m : ℕ} (i j : Coord m) (h : BlockWord m) (r : Fin m) : Weight Pair :=
  pushWeight (conditional (pairWeight (3/4)) (preLocal i r) (preLocal i r (h r))) (tailLocal j r)

theorem localTail_valid {m : ℕ} (i j : Coord m) (h : BlockWord m) (r : Fin m) :
    Valid (localTail i j h r) :=
  push_valid (conditional_posprefix_valid (pair_weight_full (by norm_num) (by norm_num)) _ _) _

theorem suffix_factor {m : ℕ} (i j : Coord m) (h : BlockWord m) :
    paddedSuffixLaw (mu m) i j h=productWeight (localTail i j h) :=
  conditional_push_product (fun _=>pairWeight (3/4)) (preLocal i) (tailLocal j) h

/-- A coordinate block strictly before the first retained suffix coordinate
has a deterministic zero padding, irrespective of the conditioning history. -/
theorem localTail_before {m : ℕ} (i j : Coord m) (h k : BlockWord m) (r : Fin m) (hr : r<j.1) :
    localTail i j h r=localTail i j k r := by
  funext z
  have hh := conditional_posprefix_valid (pair_weight_full (by norm_num : (0:ℝ)<3/4) (by norm_num))
      (preLocal i r) (h r)
  have hk := conditional_posprefix_valid (pair_weight_full (by norm_num : (0:ℝ)<3/4) (by norm_num))
      (preLocal i r) (k r)
  unfold localTail
  rw [tail_before j r hr,push_const hh,push_const hk]

/-- A block strictly after the last conditioned coordinate is unconditioned,
so its suffix contribution is independent of the history. -/
theorem localTail_after {m : ℕ} (i j : Coord m) (h k : BlockWord m) (r : Fin m) (hr : i.1<r) :
    localTail i j h r=localTail i j k r := by
  unfold localTail
  rw [pre_after i r hr]

theorem raw_different_block {m : ℕ} (i j : Coord m) (hi : i.1<j.1) (h k : BlockWord m) :
    sourceEtaRaw (mu m) i j h k=0 := by
  unfold sourceEtaRaw
  rw [sourceTV_eq_padded,suffix_factor,suffix_factor]
  have H : localTail i j h=localTail i j k := by
    funext r
    by_cases hr : r<j.1
    · exact localTail_before i j h k r hr
    · exact localTail_after i j h k r (hi.trans_le (le_of_not_gt hr))
  rw [H,tv_self]

/-- The nonzero local conditional mass from the fixed pair law: after
conditioning on the first bit b, the second is b with probability 3/4
and the other bit with probability 1/4. The first coordinate is padding. -/
def midLaw (b : Bool) (z : Pair) : ℝ :=
  if z.1=false then if z.2=b then 3/4 else 1/4 else 0

theorem midLaw_formula (a : Pair) (z : Pair) :
    pushWeight (conditional (pairWeight (3/4)) firstOnly (firstOnly a)) secondOnly z=midLaw a.1 z := by
  classical
  rcases a with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [pushWeight,mass,conditional,restrictWeight,firstOnly,secondOnly,midLaw,pairWeight,Fintype.sum_prod_type]

theorem midLaw_tv (b c : Bool) : tv (midLaw b) (midLaw c)=(if b=c then 0 else 1/2) := by
  cases b <;> cases c <;> norm_num [tv,midLaw,Fintype.sum_prod_type]

theorem localTail_mid {m : ℕ} (r : Fin m) (h : BlockWord m) :
    localTail (r,false) (r,true) h r=midLaw (h r).1 := by
  funext z
  unfold localTail
  rw [pre_first,tail_second]
  exact midLaw_formula (h r) z

theorem raw_same_block {m : ℕ} (r : Fin m) (h k : BlockWord m) :
    sourceEtaRaw (mu m) (r,false) (r,true) h k=
      (if (h r).1=(k r).1 then 0 else 1/2) := by
  unfold sourceEtaRaw
  rw [sourceTV_eq_padded,suffix_factor,suffix_factor]
  have H : ∀s,s≠r→localTail (r,false) (r,true) h s=localTail (r,false) (r,true) k s := by
    intro s hs
    rcases lt_or_gt_of_ne hs with hs'|hs'
    · exact localTail_before _ _ _ _ _ hs'
    · exact localTail_after _ _ _ _ _ hs'
  rw [tv_product_one _ _ (fun s=>localTail_valid _ _ _ s) r H,localTail_mid,localTail_mid,midLaw_tv]

end
end Kontorovich
