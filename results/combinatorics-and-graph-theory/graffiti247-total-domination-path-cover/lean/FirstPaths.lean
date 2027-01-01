import Models
import Parameters
import Order
import Glue
open Finset
namespace Graffiti247
noncomputable section

variable {b n:ℕ}
def blockPath (hn:2≤n) (i:Fin b) : List (V b n 1) :=
  (BlockOrder.path (oneV hn) (zeroV hn)).map (fun x=>Sum.inr (i,x))

lemma blockPath_nodup (hn:2≤n) (i:Fin b) : (blockPath hn i).Nodup := by
  unfold blockPath
  exact (BlockOrder.unique_path (zero_ne_one hn).symm).map (fun x y h=>congrArg Prod.snd (Sum.inr.inj h))

lemma blockPath_mem (hn:2≤n) (i:Fin b) (x:Fin n) : Sum.inr (i,x)∈blockPath hn i:=
  List.mem_map.mpr ⟨x,BlockOrder.mem_path _ _ _,rfl⟩

lemma blockPath_sep (hn:2≤n) (i j:Fin b) (v:V b n 1)
    (hi:v∈blockPath hn i) (hj:v∈blockPath hn j) : i=j := by
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp hi
  obtain ⟨y,_,he⟩:=List.mem_map.mp hj
  exact (congrArg Prod.fst (Sum.inr.inj he)).symm

lemma blockPath_nohub (hn:2≤n) (i:Fin b) : (Sum.inl 0:V b n 1)∉blockPath hn i:=by
  intro h; obtain ⟨x,_,hx⟩:=List.mem_map.mp h; exact Sum.inr_ne_inl hx

@[simp] lemma blockPath_head (hn:2≤n) (i:Fin b) : (blockPath hn i).head?=some (.inr (i,oneV hn)) := by rfl
@[simp] lemma blockPath_last (hn:2≤n) (i:Fin b) : (blockPath hn i).getLast?=some (.inr (i,zeroV hn)) := by
  unfold blockPath BlockOrder.path
  rw [←List.cons_append,List.map_append,List.getLast?_append_of_ne_nil]
  · rfl
  · simp

lemma blockPath_chain (hn:3≤n) (i:Fin b) : (blockPath (by omega:2≤n) i).IsChain ((firstModel (by omega:2≤n)).graph b).Adj := by
  let hn2:2≤n:=by omega
  let M:=firstModel hn2
  let R:Fin n→Fin n→Prop:=fun x y=>x≠y ∧ M.mate x≠y
  have H: (BlockOrder.path (oneV hn2) (zeroV hn2)).IsChain R:=by
    apply BlockOrder.chain R (w:=twoV hn) (zero_ne_one hn2).symm (two_ne_one hn) (two_ne_zero hn)
    intro u v huv huz h
    refine ⟨huv,?_⟩
    by_cases h':u=oneV hn2
    · subst u; rw [first_mate_one]; exact (h.resolve_left (by simp)).symm
    · rw [first_mate_other hn2 huz h']; exact huv
  apply List.isChain_map_of_isChain _ (R:=R) _ H
  intro x y he; exact ⟨rfl,he.1,he.2⟩

lemma blockPath_link {n b:ℕ} (hn:3≤n) (i j:Fin b) :
  (blockPath (by omega:2≤n) i ++ (Sum.inl 0:V b n 1)::blockPath (by omega:2≤n) j).IsChain
    ((firstModel (by omega:2≤n)).graph b).Adj := by
  let hn2:2≤n:=by omega
  have h2: ((Sum.inl 0:V b n 1)::blockPath hn2 j).IsChain ((firstModel hn2).graph b).Adj:=by
    apply List.isChain_cons.mpr
    refine ⟨?_,blockPath_chain hn j⟩
    intro v hv; rw [blockPath_head] at hv
    have H:v=Sum.inr (j,oneV hn2):=by simpa [eq_comm] using hv
    subst v; exact first_port_one hn2
  apply (blockPath_chain hn i).append h2
  intro x hx y hy
  rw [blockPath_last] at hx
  have H:x=Sum.inr (i,zeroV hn2):=by simpa [eq_comm] using hx
  have H':y=Sum.inl 0:=by simpa [eq_comm] using hy
  subst x; subst y
  exact first_port_zero hn2

/-- The first graph has a partition into b−1 paths, obtained by joining two
block Hamilton paths through the single cut vertex. -/
theorem first_path_witness (hn:3≤n) (hb:2≤b) : ∃ ps:List (List (V b n 1)),ps.length=b-1 ∧
    PathCover ((firstModel (by omega:2≤n)).graph b) ps := by
  let hn2:2≤n:=by omega
  let i:Fin b:=⟨0,by omega⟩
  let j:Fin b:=⟨1,by omega⟩
  have hij:i≠j:=by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hcov:∀ v:V b n 1,v=Sum.inl 0 ∨ ∃ i:Fin b,v∈blockPath hn2 i:=by
    intro v; cases v with
    | inl z => left; exact congrArg Sum.inl (Subsingleton.elim z 0)
    | inr v => rcases v with ⟨i,x⟩; exact Or.inr ⟨i,blockPath_mem hn2 i x⟩
  obtain ⟨ps,hl,hgood,hnd,hall⟩:=Glue.glue (blockPath hn2) ((firstModel hn2).graph b).Adj i j hij (Sum.inl 0)
    (blockPath_nodup hn2) (blockPath_sep hn2) (blockPath_nohub hn2) hcov
    (fun i=>⟨by simp [blockPath,BlockOrder.path],blockPath_chain hn i⟩) (blockPath_link hn i j)
  exact ⟨ps,by simpa using hl,⟨hgood,hnd,hall⟩⟩

theorem first_pnum (hn:3≤n) (hb:2≤b) : pnum ((firstModel (by omega:2≤n)).graph b)=b-1 := by
  apply le_antisymm
  · obtain ⟨ps,hl,hps⟩:=first_path_witness hn hb
    rw [←hl]; exact pnum_le hps
  · exact cut_pnum_lower _ (by omega)
end
end Graffiti247
