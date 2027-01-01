import Motif
import Scenarios
import Explicit
import Mathlib.Tactic.FinCases
namespace Poz.Ex43Actual
open Poz
noncomputable section
abbrev Letter := Fin 3 -- 0=A, 1=B, 2=C

def m : Model Letter := ⟨[0,0],[0,1],1,2,by decide,by decide,by decide⟩

def gaps : List (List Letter) := [[0],[1],[2],[0,0],[0,1],[0,2],[1,0],[1,1],[1,2],[2,0],[2,1],[2,2]]
def words : List (List Letter) := gaps.map (fun g=>m.P++g++m.S)

def teams : List (List (Option Letter)) :=
  [[some 0,some 0,none,none,some 0,some 1],
   [some 0,some 0,none,some 0,some 1],
   [some 0,some 0,some 0,none,some 0,some 1],
   [some 0,some 0,none,some 0,some 0,some 1],
   [some 0,some 0,some 0,some 0,some 1],
   [some 0,some 0,some 0,some 0,some 0,some 1]]

lemma gap_mem {g:List Letter} (h1:1≤g.length) (h2:g.length≤2) : g∈gaps := by
  cases g with
  | nil => simp at h1
  | cons a g =>
    cases g with
    | nil => fin_cases a <;> decide
    | cons b g =>
      have hn:g.length=0:=by simp only [List.length_cons] at h2; omega
      have hg:g=[]:=List.length_eq_zero_iff.mp hn
      subst g
      fin_cases a <;> fin_cases b <;> decide

lemma gaps_length {g:List Letter} (h:g∈gaps) : 1≤g.length ∧ g.length≤2 := by
  have H : ∀ x∈gaps,1≤List.length x ∧ List.length x≤2 := by decide
  exact H g h

lemma motif_iff_words (w:List Letter) : m.motif w ↔ w∈words := by
  rw [motif_iff_concat]
  constructor
  · rintro ⟨g,h1,h2,rfl⟩
    exact List.mem_map.mpr ⟨g,gap_mem h1 h2,rfl⟩
  · intro h
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp h
    exact ⟨g,(gaps_length hg).1,(gaps_length hg).2,rfl⟩

/-- No length-six source motif has an earlier length-five motif: its fifth
symbol is A, whereas a length-five motif must end B. -/
lemma motif_good {w:List Letter} (hw:m.motif w) : m.good w := by
  intro v i hv hi
  have hwl:5≤w.length:=hw.1
  have hwh:w.length≤6:=hw.2.1
  have hvl:5≤v.length:=hv.1
  have hi1:=hi.1
  by_contra! hne
  have hw6:w.length=6:=by omega
  have hv5:v.length=5:=by omega
  have hi0:i=0:=by omega
  have hvt:=hv.2.2.2.2 1 (by decide : 1<m.S.length)
  have hwt:=hw.2.2.2.2 0 (by decide : 0<m.S.length)
  have hvl':v[4]?=some (1:Letter):=by simpa [m,hv5] using hvt
  have hwl':w[4]?=some (0:Letter):=by simpa [m,hw6] using hwt
  have H:=hi.2 4 (by omega)
  rw [hi0,zero_add,hvl',hwl'] at H
  exact (by decide : (some (0:Letter))≠some (1:Letter)) H

lemma at_iff_take_drop {B:Type*} {q w:List B} {j:ℕ} (hj:j≤w.length) :
    At q w j ↔ (w.drop j).take q.length=q := by
  constructor
  · intro h
    have H:=at_to_drop h le_rfl
    rw [Nat.sub_self] at H
    have hlen:=H.1
    simp only [zero_add] at hlen
    exact (at_same H (at_take_self (w.drop j) q.length hlen) (List.length_take_of_le hlen).symm).symm
  · intro h
    have hlen:=congrArg List.length h
    rw [List.length_take] at hlen
    have hc:q.length≤(w.drop j).length:=by omega
    have H:=at_trans (at_take_self (w.drop j) q.length hc) (at_drop_self w j hj)
    rwa [h,Nat.add_zero] at H

/-- Computable realization of original marking, with bounded search over
complete AA starts. -/
def markD (w:List Letter) (i:ℕ) : Prop :=
  (∃ j:Fin w.length, (w.drop j.val).take 2=[0,0] ∧ j.val≤i ∧ i<j.val+2) ∨ w.length-2≤i
instance (w:List Letter) (i:ℕ) : Decidable (markD w i) := by unfold markD; infer_instance

def templateD (w:List Letter) : List (Option Letter) :=
  List.ofFn (fun j:Fin w.length=>if markD w j.val then some w[j] else none)

lemma mark_iff (w:List Letter) (i:ℕ) : m.mark false w i ↔ markD w i := by
  constructor
  · intro h
    rcases h with ⟨j,hj,h1,h2⟩|hs|⟨hf,_⟩
    · have hlen:j+2≤w.length:=hj.1
      refine Or.inl ⟨⟨j,by omega⟩,?_,h1,h2⟩
      exact (at_iff_take_drop (by omega)).mp hj
    · exact Or.inr hs
    · cases hf
  · intro h
    rcases h with ⟨j,hj,h1,h2⟩|hs
    · exact Or.inl ⟨j.val,(at_iff_take_drop j.isLt.le).mpr hj,h1,h2⟩
    · exact Or.inr (Or.inl hs)

lemma templateD_eq (w:List Letter) : m.template false w=templateD w := by
  unfold Model.template templateD
  congr 1
  funext j
  by_cases h:markD w j.val
  · simp [h,(mark_iff w j.val).mpr h]
  · have hn:¬m.mark false w j.val:=fun h'=>h ((mark_iff w j.val).mp h')
    simp [h,hn]

lemma concrete_marking (t:List (Option Letter)) : t∈words.map templateD ↔ t∈teams := by
  have h1:∀ x∈words.map templateD,x∈teams := by decide
  have h2:∀ x∈teams,x∈words.map templateD := by decide
  exact ⟨h1 t,h2 t⟩

/-- The actual, not a surrogate, model has precisely the six source templates. -/
theorem exact_scenarios : m.scenarios false = {T | T∈teams} := by
  ext T
  constructor
  · rintro ⟨w,hw,hg,rfl⟩
    rw [templateD_eq]
    exact (concrete_marking _).mp (List.mem_map.mpr ⟨w,(motif_iff_words w).mp hw,rfl⟩)
  · intro h
    obtain ⟨w,hw,he⟩:=List.mem_map.mp ((concrete_marking T).mpr h)
    have hm: m.motif w:=(motif_iff_words w).mpr hw
    exact ⟨w,hm,motif_good hm,(templateD_eq w).trans he⟩

/-- The literal source matrix rows at the uniform law, using the very same
real-valued overlap function as the general theorem. -/
def table : List (List ℝ) :=
  teams.map (fun E=>teams.map (fun T=>overlap (fun _ : Letter=>(1:ℝ)/3) 1 T E))

set_option maxHeartbeats 1500000 in
theorem exact_table : table = [[81,0,0,0,0,0],[0,81,0,0,0,0],[81,81,243,0,0,0],
 [90,9,0,252,0,0],[18,90,27,9,243,0],[99,90,270,252,243,729]] := by
  norm_num [table,teams,overlap,pay,delta] <;> simp <;> norm_num

end
end Poz.Ex43Actual

namespace Poz.Ex43Actual
noncomputable section

def stakes : List ℝ := [1/81,1/81,-1/243,-1/1134,-1/1134,1/3402]
/-- The arithmetic of the source example's unique stakes and reciprocal. -/
theorem exact_stakes : table.map (fun row=>(List.zipWith (·*·) row stakes).sum)=[1,1,1,1,1,1] ∧
    stakes.sum⁻¹=3402/65 := by
  rw [exact_table]
  norm_num [stakes,List.zipWith,List.sum]
end
end Poz.Ex43Actual
