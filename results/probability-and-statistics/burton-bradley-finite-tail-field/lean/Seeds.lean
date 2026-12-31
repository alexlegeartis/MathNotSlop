import Ports
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.ModEq
namespace Burton
open scoped BigOperators
open Finset

def qSize (C:Finset Site) : ℕ := (C.card/9).sqrt

theorem q_capacity (C:Finset Site) : 9*(qSize C*qSize C)≤C.card := by
  have hs:=Nat.sqrt_le (C.card/9)
  have ht:=Nat.mul_le_mul_left 9 hs
  have hd:=Nat.div_mul_le_self C.card 9
  unfold qSize
  omega

theorem q_large {C:Finset Site} {n:ℕ} (h:9*(n*n)≤C.card) : n≤qSize C := by
  apply Nat.le_sqrt.mpr
  omega

def residue (q:ℕ) (x:ℤ) : ℕ := (x % (q:ℤ)).toNat

theorem residue_lt {q:ℕ} (hq:0<q) (x:ℤ) : residue q x<q := by
  have h1:=Int.emod_nonneg x (by omega : (q:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos x (by omega : (0:ℤ)<q)
  unfold residue
  omega

theorem residue_inj_window {q:ℕ} (hq:0<q) {x y:ℤ}
    (hlo:-(q:ℤ)<x-y) (hhi:x-y<q) (he:residue q x=residue q y) : x=y := by
  have hx:=Int.emod_nonneg x (by omega : (q:ℤ)≠0)
  have hy:=Int.emod_nonneg y (by omega : (q:ℤ)≠0)
  have he' : x%(q:ℤ)=y%(q:ℤ):=by unfold residue at he; omega
  by_cases hxy:y≤x
  · have hs: (x-y)%(q:ℤ)=0:=(Int.emod_eq_emod_iff_emod_sub_eq_zero).1 he'
    rw [Int.emod_eq_of_lt (by omega) hhi] at hs
    omega
  · have hs: (y-x)%(q:ℤ)=0:=(Int.emod_eq_emod_iff_emod_sub_eq_zero).1 he'.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega : y-x<(q:ℤ))] at hs
    omega

noncomputable def seedIndex (C:Finset Site) (z:Site) (b:Fin 9) : ℕ :=
  (residue (qSize C) (z.1-(anchor C).1)*qSize C + residue (qSize C) (z.2-(anchor C).2))*9+b.val

theorem mixed_index_lt {q r s:ℕ} (hr:r<q) (hs:s<q) (b:Fin 9) :
    (r*q+s)*9+b.val<9*(q*q) := by
  have hh:=Nat.mul_le_mul_right q (Nat.succ_le_iff.mpr hr)
  rw [Nat.succ_mul] at hh
  omega

theorem seedIndex_lt (C:Finset Site) (hq:0<qSize C) (z:Site) (b:Fin 9) :
    seedIndex C z b<C.card :=
  (mixed_index_lt (residue_lt hq _) (residue_lt hq _) b).trans_le (q_capacity C)

theorem mixed_index_inj {q r s r' s':ℕ} (hs:s<q) (hs':s'<q) (b b':Fin 9)
    (h:(r*q+s)*9+b.val=(r'*q+s')*9+b'.val) :
    r=r' ∧ s=s' ∧ b=b' := by
  have hb: b.val=b'.val:=by omega
  have hsum:r*q+s=r'*q+s':=by omega
  have he:r=r':=by
    rcases lt_trichotomy r r' with hlt|he|hgt
    · have hh:=Nat.mul_le_mul_right q (Nat.succ_le_iff.mpr hlt)
      rw [Nat.succ_mul] at hh
      omega
    · exact he
    · have hh:=Nat.mul_le_mul_right q (Nat.succ_le_iff.mpr hgt)
      rw [Nat.succ_mul] at hh
      omega
  subst r'
  exact ⟨rfl,by omega,Fin.ext hb⟩

noncomputable def seedSite (C:Finset Site) (i:ℕ) : Site :=
  if h:i<(ordered C).length then (ordered C)[i]'h else (0,0)

theorem seedSite_mem {C:Finset Site} {i:ℕ} (hi:i<C.card) : seedSite C i∈C := by
  have hh:i<(ordered C).length:=by simpa using hi
  have he:seedSite C i=(ordered C)[i]'hh:=by simp [seedSite,hi]
  rw [he]
  exact ordered_mem.mp (List.getElem_mem hh)

theorem seedSite_inj {C:Finset Site} {i j:ℕ} (hi:i<C.card) (hj:j<C.card)
    (he:seedSite C i=seedSite C j) : i=j := by
  have hi':i<(ordered C).length:=by simpa using hi
  have hj':j<(ordered C).length:=by simpa using hj
  simp only [seedSite,hi',hj',dite_true] at he
  exact (ordered_nodup C).getElem_inj_iff.mp he

/-- Each observed bit at a site receives a coefficient furnished by a
seed belonging to C. Its index is translation-invariant. -/
noncomputable def coefficient (ξ:Seed) (C:Finset Site) (z:Site) (b:Fin 9) : Bit :=
  if qSize C=0 then 0 else ξ (seedSite C (seedIndex C z b))

theorem coefficient_local {ξ ξ':Seed} {C:Finset Site}
    (h:∀x∈C,ξ x=ξ' x) (z:Site) (b:Fin 9) :
    coefficient ξ C z b=coefficient ξ' C z b := by
  unfold coefficient
  split_ifs with hq
  · rfl
  · exact h _ (seedSite_mem (seedIndex_lt C (Nat.pos_of_ne_zero hq) z b))

def WideEnough (F:Finset Site) (q:ℕ) : Prop :=
  ∀z∈F,∀w∈F,-(q:ℤ)<z.1-w.1 ∧ z.1-w.1<q ∧ -(q:ℤ)<z.2-w.2 ∧ z.2-w.2<q

theorem wide_of_bound (F:Finset Site) {q:ℕ} (hq:2*bound F<q) : WideEnough F q := by
  intro z hz w hw
  have hz':=bound_coords hz
  have hw':=bound_coords hw
  omega

theorem seed_index_injective (C F:Finset Site) (hq:0<qSize C) (hF:WideEnough F (qSize C))
    {z w:Site} (hz:z∈F) (hw:w∈F) {b b':Fin 9}
    (he:seedIndex C z b=seedIndex C w b') : z=w ∧ b=b' := by
  unfold seedIndex at he
  have hh:=mixed_index_inj (residue_lt hq _) (residue_lt hq _) b b' he
  have hb:=hF z hz w hw
  have h1:z.1-(anchor C).1=w.1-(anchor C).1:=
    residue_inj_window hq (by omega) (by omega) hh.1
  have h2:z.2-(anchor C).2=w.2-(anchor C).2:=
    residue_inj_window hq (by omega) (by omega) hh.2.1
  exact ⟨Prod.ext (by omega) (by omega),hh.2.2⟩

theorem bank_injective (C F:Finset Site) (hq:0<qSize C) (hF:WideEnough F (qSize C)) :
    Function.Injective (fun p:F×Fin 9=>seedSite C (seedIndex C p.1.val p.2)) := by
  intro p r h
  have he:=seedSite_inj (seedIndex_lt C hq p.1.val p.2)
    (seedIndex_lt C hq r.1.val r.2) h
  have hh:=seed_index_injective C F hq hF p.1.property r.1.property he
  exact Prod.ext (Subtype.ext hh.1) hh.2

def colorBit (b:Bool) : Bit := if b then 1 else 0
theorem colorBit_injective : Function.Injective colorBit := by decide

noncomputable def constTerm (η:Color) (ξ:Seed) (C:Finset Site) : Bit :=
  ∑z∈interiorFin C,
    (coefficient ξ C z 0*colorBit (η z)+coefficient ξ C z 1*ξ z)

noncomputable def maskCoeff (ξ:Seed) (C:Finset Site) (p:Port) : Bit :=
  coefficient ξ C p.1 (Fin.natAdd 2 p.2)

noncomputable def actualSystem (η:Color) (ξ:Seed) :=
  geoSystem η (constTerm η ξ) (maskCoeff ξ)

noncomputable def actualPivot (η:Color) (ξ:Seed) : Pivot (actualSystem η ξ) :=
  canonicalPivot η (constTerm η ξ) (maskCoeff ξ)

noncomputable def masks (η:Color) (ξ:Seed) (u:Port→Bit) : Port→Bit :=
  mask (actualSystem η ξ) (actualPivot η ξ) u

def labelsToObserved (η:Color) (ξ:Seed) (M:Port→Bit) : Observed :=
  fun z b=>Fin.addCases (m:=2) (n:=7) (motive:=fun _=>Bit)
    (fun i=>if i.val=0 then colorBit (η z) else ξ z)
    (fun p=>M (z,p)) b

noncomputable def observed (η:Color) (ξ:Seed) (u:Port→Bit) : Observed :=
  labelsToObserved η ξ (masks η ξ u)

@[simp] theorem obs_marker (η:Color) (ξ:Seed) (M:Port→Bit) (z:Site) :
    labelsToObserved η ξ M z 0=colorBit (η z) := by
  change labelsToObserved η ξ M z (Fin.castAdd 7 (0:Fin 2))=_
  unfold labelsToObserved
  rw [Fin.addCases_left]
  rfl

@[simp] theorem obs_seed (η:Color) (ξ:Seed) (M:Port→Bit) (z:Site) :
    labelsToObserved η ξ M z 1=ξ z := by
  change labelsToObserved η ξ M z (Fin.castAdd 7 (1:Fin 2))=_
  unfold labelsToObserved
  rw [Fin.addCases_left]
  rfl

@[simp] theorem obs_mask (η:Color) (ξ:Seed) (M:Port→Bit) (z:Site) (p:Fin 7) :
    labelsToObserved η ξ M z (Fin.natAdd 2 p)=M (z,p) := by simp [labelsToObserved]

theorem bit_equation (η:Color) (ξ:Seed) (u:Port→Bit) (C:OpenCluster η) :
    ∑p∈portBlock C.val,masks η ξ u p =
      ∑z∈interiorFin C.val,∑b:Fin 9,coefficient ξ C.val z b*observed η ξ u z b := by
  have h:=mask_equation (actualSystem η ξ) (actualPivot η ξ) u C
  have h' : (∑p∈portBlock C.val,masks η ξ u p) =
      constTerm η ξ C.val+∑p∈sourcePorts C.val,maskCoeff ξ C.val p*masks η ξ u p:=h
  rw [h']
  unfold constTerm sourcePorts maskCoeff observed
  have hp :
      (∑p∈(interiorFin C.val).product (Finset.univ:Finset (Fin 7)),
        coefficient ξ C.val p.1 (Fin.natAdd 2 p.2)*masks η ξ u p) =
      ∑z∈interiorFin C.val,∑p:Fin 7,coefficient ξ C.val z (Fin.natAdd 2 p)*masks η ξ u (z,p) :=
    Finset.sum_product (interiorFin C.val) Finset.univ (fun p:Port=>coefficient ξ C.val p.1 (Fin.natAdd 2 p.2)*masks η ξ u p)
  rw [hp,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  conv_rhs=>rw [Fin.sum_univ_add (a:=2) (b:=7),Fin.sum_univ_two]
  change _ = coefficient ξ C.val z 0*labelsToObserved η ξ (masks η ξ u) z 0 + coefficient ξ C.val z 1*labelsToObserved η ξ (masks η ξ u) z 1 + ∑ p:Fin 7,coefficient ξ C.val z (Fin.natAdd 2 p)*labelsToObserved η ξ (masks η ξ u) z (Fin.natAdd 2 p)
  simp only [obs_marker,obs_seed,obs_mask]

end Burton
