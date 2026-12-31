import LowKey
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

lemma next_asc_blocks {r s:ℕ} (α β:Perm r) (g:Gap r s) {v w:Fin (r+s+r)}
    (hvw:v<w) (h:Next (arranged α β g) v w):
    block α β g v<block α β g w:=by
  rcases (arranged_lt α β g v w).mp (next_lt h) with h|⟨_,h⟩
  · exact h
  · exact False.elim ((not_lt_of_ge hvw.le) h)

/-- The only ascending adjacent pairs in the constructed permutation
are precisely the designated low-to-high pairs. -/
lemma only_pair_ascents {r s:ℕ} (α β:Perm r) (g:Gap r s) {v w:Fin (r+s+r)}
    (hvw:v<w) (h:Next (arranged α β g) v w):
    ∃ i:Fin r, v=low (α i) ∧ w=high (β i):=by
  have hb:=next_asc_blocks α β g hvw h
  rcases value_cases v with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · let i:=α.symm a
    have hv:low (s:=s) (α i)=low a:=by simp [i]
    have hvl:block α β g (low a)=3*i.val+1:=block_low α β g a
    have hi:block α β g (high (β i))=3*i.val+2:=block_pair_high α β g i
    have he:block α β g w=3*i.val+2:=by
      by_contra hn
      have h1:block α β g (low a)<block α β g (high (β i)):=by omega
      have h2:block α β g (high (β i))<block α β g w:=by omega
      exact next_no_middle h _ ⟨arranged_block_lt α β g h1,arranged_block_lt α β g h2⟩
    exact ⟨i,hv.symm,block_high_unique α β g i w he⟩
  · let j:ℕ:=(g a).val
    have ha:block α β g (mid a)=3*j:=block_mid α β g a
    have hp: j<r ∧ 3*j+1<block α β g w :=by
      rcases value_cases w with ⟨b,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩
      · change r+a.val<b.val at hvw
        omega
      · simp only [block_mid] at hb ⊢
        have hh: (g b).val<r+1:=(g b).isLt
        omega
      · rw [block_high] at hb ⊢
        have hh:(β.symm b).val<r:=(β.symm b).isLt
        omega
    let i:Fin r:=⟨j,hp.1⟩
    have hi:block α β g (low (α i))=3*j+1:=block_pair_low α β g i
    have h1:block α β g (mid a)<block α β g (low (α i)):=by omega
    have h2:block α β g (low (α i))<block α β g w:=by omega
    exact False.elim (next_no_middle h _ ⟨arranged_block_lt α β g h1,arranged_block_lt α β g h2⟩)
  · rcases value_cases w with ⟨b,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩
    · change r+s+a.val<b.val at hvw
      omega
    · change r+s+a.val<r+b.val at hvw
      omega
    · let i:=β.symm b
      have h1:block α β g (high a)<block α β g (low (α i)):=by
        rw [block_high,block_pair_low]
        rw [block_high,block_high] at hb
        dsimp [i]
        omega
      have h2:block α β g (low (α i))<block α β g (high b):=by
        rw [block_pair_low,block_high]
        dsimp [i]
        omega
      exact False.elim (next_no_middle h _ ⟨arranged_block_lt α β g h1,arranged_block_lt α β g h2⟩)

/-- The paired-rank condition ensures actual vincular avoidance. -/
theorem arranged_avoids {r s:ℕ} (α β:Perm r) (g:Gap r s) (hr:GoodRanks α β):
    Avoids (arranged α β g):=by
  intro a b c d hab hbc hcd h1 h2 h3
  obtain ⟨i,hai,hci⟩:=only_pair_ascents α β g (hab.trans hbc) h1
  obtain ⟨j,hbj,hdj⟩:=only_pair_ascents α β g (hbc.trans hcd) h2
  rw [hai,hbj] at hab
  rw [hci,hdj] at hcd
  rw [hci,hbj] at h3
  have hij:i<j:=by
    have h:= (arranged_lt α β g (high (β i)) (low (α j))).mp h3
    rw [block_pair_high,block_pair_low] at h
    change i.val<j.val
    omega
  have ha:α i<α j:=hab
  have hc:β i<β j:=by
    change r+s+(β i).val<r+s+(β j).val at hcd
    exact Fin.lt_iff_val_lt_val.mpr (by omega)
  exact hr i j hij ha hc

lemma low_order {r s:ℕ} (α β:Perm r) (g:Gap r s) (a b:Fin r):
    arranged α β g (low a)<arranged α β g (low b)↔α.symm a<α.symm b:=by
  rw [arranged_lt,block_low,block_low]
  constructor
  · rintro (h|⟨he,h⟩)
    · exact Fin.lt_iff_val_lt_val.mpr (by omega)
    · have hh:α.symm a=α.symm b:=Fin.ext (by omega)
      have he':a=b:=α.symm.injective hh
      subst b
      exact False.elim (lt_irrefl _ h)
  · intro h
    exact Or.inl (by change (α.symm a).val<(α.symm b).val at h; omega)

lemma high_order {r s:ℕ} (α β:Perm r) (g:Gap r s) (a b:Fin r):
    arranged α β g (high a)<arranged α β g (high b)↔β.symm a<β.symm b:=by
  rw [arranged_lt,block_high,block_high]
  constructor
  · rintro (h|⟨he,h⟩)
    · exact Fin.lt_iff_val_lt_val.mpr (by omega)
    · have hh:β.symm a=β.symm b:=Fin.ext (by omega)
      have he':a=b:=β.symm.injective hh
      subst b
      exact False.elim (lt_irrefl _ h)
  · intro h
    exact Or.inl (by change (β.symm a).val<(β.symm b).val at h; omega)

lemma mid_low_order {r s:ℕ} (α β:Perm r) (g:Gap r s) (a:Fin s) (i:Fin r):
    arranged α β g (mid a)<arranged α β g (low (α i))↔(g a).val≤i.val:=by
  rw [arranged_lt,block_mid,block_pair_low]
  constructor
  · rintro (h|⟨h,_⟩) <;> omega
  · intro h; exact Or.inl (by omega)

/-- The construction is injective in both rank permutations and every
middle-value gap choice. -/
theorem arranged_injective {r s:ℕ} (α β α' β':Perm r) (g g':Gap r s)
    (h:arranged α β g=arranged α' β' g'):
    α=α' ∧ β=β' ∧ g=g':=by
  have hαmono:StrictMono (fun i:Fin r=>α'.symm (α i)):=by
    intro i j hij
    apply (low_order α' β' g' (α i) (α j)).mp
    rw [←h]
    exact (low_order α β g _ _).mpr (by simpa using hij)
  have hα:=hαmono.eq_id
  have ha:α=α':=by
    apply Equiv.ext
    intro i
    have he:=congrFun hα i
    change α'.symm (α i)=i at he
    exact (α'.symm_apply_eq.mp he)
  subst α'
  have hβmono:StrictMono (fun i:Fin r=>β'.symm (β i)):=by
    intro i j hij
    apply (high_order α β' g' (β i) (β j)).mp
    rw [←h]
    exact (high_order α β g _ _).mpr (by simpa using hij)
  have hβ:=hβmono.eq_id
  have hb:β=β':=by
    apply Equiv.ext
    intro i
    have he:=congrFun hβ i
    change β'.symm (β i)=i at he
    exact (β'.symm_apply_eq.mp he)
  subst β'
  refine ⟨rfl,rfl,?_⟩
  funext a
  by_contra hn
  have hh:∀ i:Fin r,(g a).val≤i.val↔(g' a).val≤i.val:=by
    intro i
    rw [←mid_low_order α β g a i,←mid_low_order α β g' a i,h]
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · let i:Fin r:=⟨(g a).val,by have h1:=(g' a).isLt; change (g a).val<(g' a).val at hlt; omega⟩
    have h' := (hh i).mp (show (g a).val≤i.val from le_rfl)
    change (g' a).val≤(g a).val at h'
    exact (not_le_of_gt hlt) h'
  · let i:Fin r:=⟨(g' a).val,by have h1:=(g a).isLt; change (g' a).val<(g a).val at hgt; omega⟩
    have h' := (hh i).mpr (show (g' a).val≤i.val from le_rfl)
    change (g a).val≤(g' a).val at h'
    exact (not_le_of_gt hgt) h'

def lowerMap (r s:ℕ):RankPair r×Gap r s→Avoider (r+s+r):=
  fun h=>⟨arranged h.1.val.1 h.1.val.2 h.2,arranged_avoids _ _ _ h.1.property⟩

theorem lower_bound (r s:ℕ):
    Gcount r*(r+1)^s≤A (r+s+r):=by
  have hinj:Injective (lowerMap r s):=by
    intro x y h
    have he:=arranged_injective _ _ _ _ _ _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Prod.ext he.1 he.2.1)) he.2.2
  have hc:=Fintype.card_le_of_injective (lowerMap r s) hinj
  simpa [A,Gcount,Fintype.card_prod,Fintype.card_fun,Gap] using hc

#print axioms only_pair_ascents
#print axioms arranged_avoids
#print axioms lower_bound
end Elizalde
