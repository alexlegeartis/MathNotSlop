import BaseHubEnergy

open Matrix BigOperators Finset
namespace ACH
noncomputable section

/-- Pair index j represents consecutive cycles 2j,2j+1. Remainder
indices arise only when r is odd. -/
def pairFin {r : ℕ} (j : Fin (r/2)) (b : Bool) : Fin r :=
  ⟨2*j.val+(if b then 1 else 0),by have h:=j.isLt; cases b <;> simp <;> omega⟩

def remFin {r : ℕ} (j : Fin (r%2)) : Fin r :=
  ⟨2*(r/2)+j.val,by have h:=j.isLt; omega⟩

theorem pairFin_lt {r : ℕ} (j : Fin (r/2)) (b : Bool) :
    (pairFin j b).val<2*(r/2) := by
  have hj:=j.isLt
  cases b <;> simp [pairFin] <;> omega

theorem pairFin_inj {r : ℕ} {j k : Fin (r/2)} {b c : Bool}
    (h : pairFin j b=pairFin k c) : j=k ∧ b=c := by
  have hv := congrArg (fun x : Fin r => x.val) h
  change 2*j.val+(if b then 1 else 0)=2*k.val+(if c then 1 else 0) at hv
  cases b <;> cases c <;> simp at hv
  · exact ⟨Fin.ext (by omega),rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega),rfl⟩

theorem remFin_injective {r : ℕ} : Function.Injective (@remFin r) := by
  intro i j h
  have h' := congrArg (fun x : Fin r => x.val) h
  change 2*(r/2)+i.val=2*(r/2)+j.val at h'
  exact Fin.ext (by omega)

theorem pairFin_ne_rem {r : ℕ} (j : Fin (r/2)) (b : Bool) (k : Fin (r%2)) :
    pairFin j b≠remFin k := by
  intro h
  have hl := pairFin_lt j b
  rw [h] at hl
  change 2*(r/2)+k.val<2*(r/2) at hl
  omega

/-- Regroup the two cycles by their bipartition, so the off-diagonal
matrix is exactly [[B,E00],[0,B]]. The first coordinate of the
result says which cycle, not which bipartition colour. -/
def pairGrouping : (Cyc⊕Cyc) ≃ Bool×CVertex where
  toFun := fun
    | Sum.inl (Sum.inl i) => (false,Sum.inl i)
    | Sum.inl (Sum.inr i) => (true,Sum.inl i)
    | Sum.inr (Sum.inl i) => (false,Sum.inr i)
    | Sum.inr (Sum.inr i) => (true,Sum.inr i)
  invFun := fun
    | (false,Sum.inl i) => Sum.inl (Sum.inl i)
    | (true,Sum.inl i) => Sum.inl (Sum.inr i)
    | (false,Sum.inr i) => Sum.inr (Sum.inl i)
    | (true,Sum.inr i) => Sum.inr (Sum.inr i)
  left_inv := by rintro ((i|i)|(i|i)) <;> rfl
  right_inv := by rintro ⟨b,i|i⟩ <;> cases b <;> rfl

abbrev ChainIndex (r : ℕ) := Sum Unit (Sum (Fin (r/2)) (Fin (r%2)))
def ChainFiber (r l : ℕ) : ChainIndex r→Type
  | Sum.inl _ => Fin l
  | Sum.inr (Sum.inl _) => Cyc⊕Cyc
  | Sum.inr (Sum.inr _) => CVertex

instance (r l : ℕ) (i : ChainIndex r) : Fintype (ChainFiber r l i) := by
  rcases i with _|i|i <;> unfold ChainFiber <;> infer_instance
instance (r l : ℕ) (i : ChainIndex r) : DecidableEq (ChainFiber r l i) := by
  rcases i with _|i|i <;> unfold ChainFiber <;> infer_instance

def pairVertex {r : ℕ} (j : Fin (r/2)) (z : Cyc⊕Cyc) : Fin r×CVertex :=
  (pairFin j (pairGrouping z).1,(pairGrouping z).2)

def chainRelabel (r l : ℕ) : (Σ i : ChainIndex r, ChainFiber r l i)→Vertex r l
  | ⟨Sum.inl _,v⟩ => Sum.inl v
  | ⟨Sum.inr (Sum.inl j),v⟩ => Sum.inr (pairVertex j v)
  | ⟨Sum.inr (Sum.inr j),v⟩ => Sum.inr (remFin j,v)

theorem pairVertex_inj {r : ℕ} {j k : Fin (r/2)} {u v : Cyc⊕Cyc}
    (h : pairVertex j u=pairVertex k v) : j=k ∧ u=v := by
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  obtain ⟨hj,hb⟩ := pairFin_inj hf
  exact ⟨hj,pairGrouping.injective (Prod.ext hb hs)⟩

theorem chainRelabel_injective (r l : ℕ) : Function.Injective (chainRelabel r l) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  rcases i with i|i|i <;> rcases j with j|j|j
  · cases i; cases j
    have he := Sum.inl.inj h
    subst v; rfl
  · exact False.elim (by change Sum.inl u=Sum.inr (pairVertex j v) at h; simp at h)
  · exact False.elim (by change Sum.inl u=Sum.inr (remFin j,v) at h; simp at h)
  · exact False.elim (by change Sum.inr (pairVertex i u)=Sum.inl v at h; simp at h)
  · obtain ⟨hi,hu⟩ := pairVertex_inj (Sum.inr.inj h)
    subst j; subst v; rfl
  · exact False.elim (pairFin_ne_rem i (pairGrouping u).1 j
      (congrArg Prod.fst (Sum.inr.inj h)))
  · exact False.elim (by change Sum.inr (remFin i,u)=Sum.inl v at h; simp at h)
  · exact False.elim (pairFin_ne_rem j (pairGrouping v).1 i
      (congrArg Prod.fst (Sum.inr.inj h)).symm)
  · have he := Sum.inr.inj h
    have hi := remFin_injective (congrArg Prod.fst he)
    subst j
    have hu : u=v := congrArg Prod.snd he
    subst v; rfl

theorem chainRelabel_surjective (r l : ℕ) : Function.Surjective (chainRelabel r l) := by
  rintro (u|⟨i,u⟩)
  · exact ⟨⟨Sum.inl (),u⟩,rfl⟩
  · by_cases hi : i.val<2*(r/2)
    · let j : Fin (r/2) := ⟨i.val/2,by omega⟩
      let b : Bool := if i.val%2=1 then true else false
      have he : pairFin j b=i := by
        apply Fin.ext
        change 2*(i.val/2)+(if b then 1 else 0)=i.val
        unfold b
        by_cases h : i.val%2=1 <;> simp [h] <;> omega
      refine ⟨⟨Sum.inr (Sum.inl j),pairGrouping.symm (b,u)⟩,?_⟩
      simp [chainRelabel,pairVertex,he]
    · let j : Fin (r%2) := ⟨i.val-2*(r/2),by have h:=i.isLt; omega⟩
      have he : remFin j=i := Fin.ext (by unfold remFin j; simp; omega)
      exact ⟨⟨Sum.inr (Sum.inr j),u⟩,congrArg Sum.inr (Prod.ext he rfl)⟩

def chainEquiv (r l : ℕ) : (Σ i : ChainIndex r, ChainFiber r l i) ≃ Vertex r l :=
  Equiv.ofBijective (chainRelabel r l) ⟨chainRelabel_injective r l,chainRelabel_surjective r l⟩

def chainMatBlocks (r l : ℕ) : Matrix (Σ i : ChainIndex r, ChainFiber r l i)
    (Σ i : ChainIndex r, ChainFiber r l i) ℝ :=
  (graphMatrix (chainGraph r l)).submatrix (chainEquiv r l) (chainEquiv r l)

theorem chainMatBlocks_hermitian (r l : ℕ) : (chainMatBlocks r l).IsHermitian :=
  hermitian_submatrix (graphMatrix_hermitian (chainGraph r l)) _

theorem chain_path_block (r l : ℕ) (i : Unit) :
    subBlock (chainMatBlocks r l) (Sum.inl i)=graphMatrix (pathGraph l) := by
  cases i
  ext u v
  change graphMatrix (chainGraph r l) (Sum.inl u) (Sum.inl v)=graphMatrix (pathGraph l) u v
  by_cases h : pathAdj u v <;>
    simp [graphMatrix,chainGraph,chainAdj,baseAdj,chainLinkAdj,pathGraph,h]

theorem chain_rem_block (r l : ℕ) (i : Fin (r%2)) :
    subBlock (chainMatBlocks r l) (Sum.inr (Sum.inr i))=cycleA := by
  rw [← graphMatrix_cycle]
  ext u v
  change graphMatrix (chainGraph r l) (Sum.inr (remFin i,u)) (Sum.inr (remFin i,v))=
    graphMatrix cycleGraph u v
  by_cases h : cycleAdj u v <;>
    simp [graphMatrix,chainGraph,chainAdj,baseAdj,chainLinkAdj,cycleGraph,h]

/-- Every diagonal paired block is exactly two cycles joined by
the one intended bridge. Other inter-pair and path edges lie off
the diagonal blocks, as required for the pinching argument. -/
theorem chain_pair_block (r l : ℕ) (j : Fin (r/2)) :
    subBlock (chainMatBlocks r l) (Sum.inr (Sum.inl j))=pairedA := by
  ext u v
  change graphMatrix (chainGraph r l) (Sum.inr (pairVertex j u))
    (Sum.inr (pairVertex j v))=pairedA u v
  have hne : pairFin j false≠pairFin j true := fun h => Bool.noConfusion (pairFin_inj h).2
  have hne' : pairFin j true≠pairFin j false := Ne.symm hne
  have heven : (pairFin j false).val=2*j.val := by simp [pairFin]
  have hodd : (pairFin j true).val=2*j.val+1 := by simp [pairFin]
  rcases u with (u|u)|(u|u) <;> rcases v with (v|v)|(v|v) <;>
    simp [pairVertex,pairGrouping,graphMatrix,chainGraph,chainAdj,baseAdj,
      chainLinkAdj,cycleAdj,link3,pairedA,offdiag,pairB,B3,E00,left0,right0,
      hne,hne',heven,hodd,Fin.val_eq_zero_iff] <;>
    (try split_ifs) <;> simp_all <;> omega

theorem chain_path_energy (r l : ℕ) (i : Unit) :
    energy (subBlock (chainMatBlocks r l) (Sum.inl i))
      (subBlock_hermitian (chainMatBlocks_hermitian r l) (Sum.inl i))=
    graphEnergy (pathGraph l) := energy_congr _ _ (chain_path_block r l i)

theorem chain_rem_energy (r l : ℕ) (i : Fin (r%2)) :
    energy (subBlock (chainMatBlocks r l) (Sum.inr (Sum.inr i)))
      (subBlock_hermitian (chainMatBlocks_hermitian r l) (Sum.inr (Sum.inr i)))=8 :=
  (energy_congr _ _ (chain_rem_block r l i)).trans cycle_energy

theorem chain_pair_energy (r l : ℕ) (j : Fin (r/2)) :
    16+2*gamma≤energy (subBlock (chainMatBlocks r l) (Sum.inr (Sum.inl j)))
      (subBlock_hermitian (chainMatBlocks_hermitian r l) (Sum.inr (Sum.inl j))) := by
  exact paired_energy_lower.trans_eq (energy_congr
    (subBlock_hermitian (chainMatBlocks_hermitian r l) (Sum.inr (Sum.inl j)))
    (offdiag_hermitian pairB) (chain_pair_block r l j)).symm

/-- The actual chain energy gains 2γ for each pair of successive cycles
over the disjoint path-plus-cycles baseline. -/
theorem chain_energy_lower (r l : ℕ) :
    8*r+graphEnergy (pathGraph l)+2*(r/2:ℕ)*gamma≤graphEnergy (chainGraph r l) := by
  let A := chainMatBlocks r l
  have hr : energy A (chainMatBlocks_hermitian r l)=graphEnergy (chainGraph r l) :=
    energy_reindex (chainEquiv r l) (graphMatrix (chainGraph r l)) (graphMatrix_hermitian (chainGraph r l))
  have h := energy_pinching_lower A (chainMatBlocks_hermitian r l)
  rw [hr] at h
  have hp : (∑ j : Fin (r/2), (16+2*gamma))≤
      ∑ j : Fin (r/2),energy (subBlock A (Sum.inr (Sum.inl j)))
        (subBlock_hermitian (chainMatBlocks_hermitian r l) (Sum.inr (Sum.inl j))) :=
    Finset.sum_le_sum (fun j _ => chain_pair_energy r l j)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp only [A,chain_path_energy,chain_rem_energy,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
  have he : (2:ℝ)*(r/2:ℕ)+(r%2:ℕ)=(r:ℝ) := by exact_mod_cast (show 2*(r/2)+r%2=r by omega)
  nlinarith

#print axioms chainRelabel_injective
#print axioms chainRelabel_surjective
#print axioms chain_pair_block
#print axioms chain_energy_lower
end
end ACH
