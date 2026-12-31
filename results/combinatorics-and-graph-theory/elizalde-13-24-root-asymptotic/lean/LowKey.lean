import RankSort

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def low {r s:ℕ} (a:Fin r):Fin (r+s+r):=⟨a.val,by omega⟩
def mid {r s:ℕ} (a:Fin s):Fin (r+s+r):=⟨r+a.val,by omega⟩
def high {r s:ℕ} (a:Fin r):Fin (r+s+r):=⟨r+s+a.val,by omega⟩

lemma low_val {r s:ℕ} (a:Fin r):(low (s:=s) a).val=a.val:=rfl
lemma mid_val {r s:ℕ} (a:Fin s):(mid (r:=r) a).val=r+a.val:=rfl
lemma high_val {r s:ℕ} (a:Fin r):(high (s:=s) a).val=r+s+a.val:=rfl

lemma value_cases {r s:ℕ} (v:Fin (r+s+r)):
    (∃ a:Fin r,v=low a)∨(∃ a:Fin s,v=mid a)∨(∃ a:Fin r,v=high a):=by
  by_cases hl:v.val<r
  · exact Or.inl ⟨⟨v.val,hl⟩,Fin.ext rfl⟩
  by_cases hm:v.val<r+s
  · exact Or.inr (Or.inl ⟨⟨v.val-r,by omega⟩,Fin.ext (by simp [mid] <;> omega)⟩)
  · exact Or.inr (Or.inr ⟨⟨v.val-(r+s),by omega⟩,Fin.ext (by simp [high] <;> omega)⟩)

abbrev Gap (r s:ℕ):=Fin s→Fin (r+1)

/-- First key coordinate: the middle-value gap precedes the low/high
pair of the same index; the two values of pair i have consecutive
blocks 3i+1,3i+2, with no block in between. -/
def block {r s:ℕ} (α β:Perm r) (g:Gap r s) (v:Fin (r+s+r)):ℕ:=
  if hl:v.val<r then 3*(α.symm ⟨v.val,hl⟩).val+1
  else if hm:v.val<r+s then 3*(g ⟨v.val-r,by omega⟩).val
  else 3*(β.symm ⟨v.val-(r+s),by omega⟩).val+2

lemma block_low {r s:ℕ} (α β:Perm r) (g:Gap r s) (a:Fin r):
    block α β g (low a)=3*(α.symm a).val+1:=by
  unfold block
  rw [dif_pos (show (low (s:=s) a).val<r from a.isLt)]
  rfl

lemma block_mid {r s:ℕ} (α β:Perm r) (g:Gap r s) (a:Fin s):
    block α β g (mid a)=3*(g a).val:=by
  unfold block
  rw [dif_neg (show ¬(mid (r:=r) a).val<r from by simp [mid] <;> omega)]
  rw [dif_pos (show (mid (r:=r) a).val<r+s from by simp [mid] <;> omega)]
  congr 2
  apply Fin.ext
  simp [mid]

lemma block_high {r s:ℕ} (α β:Perm r) (g:Gap r s) (a:Fin r):
    block α β g (high a)=3*(β.symm a).val+2:=by
  unfold block
  rw [dif_neg (show ¬(high (s:=s) a).val<r from by simp [high] <;> omega)]
  rw [dif_neg (show ¬(high (s:=s) a).val<r+s from by simp [high] <;> omega)]
  congr 3
  apply Fin.ext
  simp [high]

/-- Second coordinate sorts every gap by strictly decreasing actual
integer value. Using a lexicographic key avoids arbitrary tie order. -/
def key {r s:ℕ} (α β:Perm r) (g:Gap r s) (v:Fin (r+s+r)):ℕ×ₗℕ:=
  toLex (block α β g v,r+s+r-v.val)

lemma key_inj {r s:ℕ} (α β:Perm r) (g:Gap r s):Injective (key α β g):=by
  intro a b h
  have he:=congrArg (fun p:ℕ×ₗℕ=>(ofLex p).2) h
  change r+s+r-a.val=r+s+r-b.val at he
  exact Fin.ext (by omega)

def arranged {r s:ℕ} (α β:Perm r) (g:Gap r s):Perm (r+s+r):=
  rankPerm (key α β g) (key_inj α β g)

lemma arranged_lt {r s:ℕ} (α β:Perm r) (g:Gap r s) (v w:Fin (r+s+r)):
    arranged α β g v<arranged α β g w↔
      block α β g v<block α β g w ∨
        block α β g v=block α β g w ∧ w<v:=by
  rw [arranged,rankPerm_lt]
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  change _ ∨ _ ∧ r+s+r-v.val<r+s+r-w.val ↔ _ ∨ _ ∧ w.val<v.val
  have he:(r+s+r-v.val<r+s+r-w.val)↔w.val<v.val:=by omega
  rw [he]

lemma arranged_block_lt {r s:ℕ} (α β:Perm r) (g:Gap r s) {v w:Fin (r+s+r)}
    (h:block α β g v<block α β g w):arranged α β g v<arranged α β g w:=
  (arranged_lt α β g v w).mpr (Or.inl h)

lemma block_pair_low {r s:ℕ} (α β:Perm r) (g:Gap r s) (i:Fin r):
    block α β g (low (α i))=3*i.val+1:=by rw [block_low,Equiv.symm_apply_apply]

lemma block_pair_high {r s:ℕ} (α β:Perm r) (g:Gap r s) (i:Fin r):
    block α β g (high (β i))=3*i.val+2:=by rw [block_high,Equiv.symm_apply_apply]

lemma block_low_unique {r s:ℕ} (α β:Perm r) (g:Gap r s) (i:Fin r) (v:Fin (r+s+r))
    (h:block α β g v=3*i.val+1):v=low (α i):=by
  rcases value_cases v with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [block_low] at h
    have he:α.symm a=i:=Fin.ext (by omega)
    rw [←he,Equiv.apply_symm_apply]
  · rw [block_mid] at h; omega
  · rw [block_high] at h; omega

lemma block_high_unique {r s:ℕ} (α β:Perm r) (g:Gap r s) (i:Fin r) (v:Fin (r+s+r))
    (h:block α β g v=3*i.val+2):v=high (β i):=by
  rcases value_cases v with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [block_low] at h; omega
  · rw [block_mid] at h; omega
  · rw [block_high] at h
    have he:β.symm a=i:=Fin.ext (by omega)
    rw [←he,Equiv.apply_symm_apply]

end Elizalde
