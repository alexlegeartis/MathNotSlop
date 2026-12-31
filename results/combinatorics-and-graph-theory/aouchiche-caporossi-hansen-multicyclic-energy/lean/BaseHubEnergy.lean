import StarThreshold
import GraphStructure
import Mathlib.Order.Interval.Finset.Fin

open Matrix BigOperators Finset SimpleGraph
namespace ACH
noncomputable section

/-- Literal real 0/1 adjacency matrix of a genuine SimpleGraph.
This is the standard SimpleGraph.adjMatrix definition; we use the
same formula directly instead of requiring a new cache module. -/
def graphMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun u v => if G.Adj u v then 1 else 0

theorem graphMatrix_hermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (graphMatrix G).IsHermitian := by
  classical
  apply hermitian_of_transpose
  ext i j
  by_cases h : G.Adj i j
  · simp [graphMatrix,h,h.symm]
  · have hh : ¬G.Adj j i := fun h' => h h'.symm
    simp [graphMatrix,h,hh]

def graphEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  energy (graphMatrix G) (graphMatrix_hermitian G)

theorem graphMatrix_cycle : graphMatrix cycleGraph=cycleA := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [graphMatrix,cycleGraph,cycleAdj,link3,cycleA,offdiag,B3] <;> split_ifs <;> simp_all

theorem graphEnergy_cycle : graphEnergy cycleGraph=8 :=
  (energy_congr _ _ graphMatrix_cycle).trans cycle_energy

abbrev BaseIndex (r : ℕ) := Sum Unit (Fin r)
def BaseFiber (r l : ℕ) : BaseIndex r→Type
  | Sum.inl _ => Fin l
  | Sum.inr _ => CVertex

instance (r l : ℕ) (i : BaseIndex r) : Fintype (BaseFiber r l i) := by
  cases i <;> unfold BaseFiber <;> infer_instance
instance (r l : ℕ) (i : BaseIndex r) : DecidableEq (BaseFiber r l i) := by
  cases i <;> unfold BaseFiber <;> infer_instance

def baseEquiv (r l : ℕ) : (Σ i : BaseIndex r, BaseFiber r l i) ≃ Vertex r l where
  toFun := fun
    | ⟨Sum.inl _,i⟩ => Sum.inl i
    | ⟨Sum.inr j,v⟩ => Sum.inr (j,v)
  invFun := fun
    | Sum.inl i => ⟨Sum.inl (),i⟩
    | Sum.inr (j,v) => ⟨Sum.inr j,v⟩
  left_inv := by rintro ⟨_|j,v⟩ <;> rfl
  right_inv := by rintro (i|⟨j,v⟩) <;> rfl

def baseBlocks (r l : ℕ) : ∀ i : BaseIndex r, Matrix (BaseFiber r l i) (BaseFiber r l i) ℝ
  | Sum.inl _ => graphMatrix (pathGraph l)
  | Sum.inr _ => graphMatrix cycleGraph

theorem baseBlocks_hermitian (r l : ℕ) (i : BaseIndex r) :
    (baseBlocks r l i).IsHermitian := by
  cases i
  · exact graphMatrix_hermitian (pathGraph l)
  · exact graphMatrix_hermitian cycleGraph

/-- Exact block-diagonal adjacency of the disjoint path and r cycles. -/
theorem base_matrix_blocks (r l : ℕ) :
    (graphMatrix (baseGraph r l)).submatrix (baseEquiv r l) (baseEquiv r l)=
      Matrix.blockDiagonal' (baseBlocks r l) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rcases i with i|i <;> rcases j with j|j
  · rcases i; rcases j
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [graphMatrix,baseGraph,baseAdj,baseEquiv,baseBlocks,pathGraph] <;> split_ifs <;> simp_all
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp)]
    simp [graphMatrix,baseGraph,baseAdj,baseEquiv]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp)]
    simp [graphMatrix,baseGraph,baseAdj,baseEquiv]
  · by_cases he : i=j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [graphMatrix,baseGraph,baseAdj,baseEquiv,baseBlocks,cycleGraph] <;> split_ifs <;> simp_all
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simpa)]
      simp [graphMatrix,baseGraph,baseAdj,baseEquiv,he]

theorem base_energy (r l : ℕ) :
    graphEnergy (baseGraph r l)=8*r+graphEnergy (pathGraph l) := by
  have hr := energy_reindex (baseEquiv r l) (graphMatrix (baseGraph r l))
    (graphMatrix_hermitian (baseGraph r l))
  have he := energy_congr
    (hermitian_submatrix (graphMatrix_hermitian (baseGraph r l)) (baseEquiv r l))
    (block_hermitian (baseBlocks r l) (baseBlocks_hermitian r l))
    (base_matrix_blocks r l)
  calc
    graphEnergy (baseGraph r l) =
        energy ((graphMatrix (baseGraph r l)).submatrix (baseEquiv r l) (baseEquiv r l))
          (hermitian_submatrix (graphMatrix_hermitian (baseGraph r l)) (baseEquiv r l)) := hr.symm
    _ = energy (Matrix.blockDiagonal' (baseBlocks r l))
          (block_hermitian (baseBlocks r l) (baseBlocks_hermitian r l)) := he
    _ = ∑ i : BaseIndex r, energy (baseBlocks r l i) (baseBlocks_hermitian r l i) :=
      energy_blockDiagonal (baseBlocks r l) (baseBlocks_hermitian r l)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      have hpath (i : Unit) : energy (baseBlocks r l (Sum.inl i))
          (baseBlocks_hermitian r l (Sum.inl i))=graphEnergy (pathGraph l) := rfl
      have hcyc (i : Fin r) : energy (baseBlocks r l (Sum.inr i))
          (baseBlocks_hermitian r l (Sum.inr i))=8 := graphEnergy_cycle
      simp only [hpath,hcyc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul]
      ring

def leafEmbed {r l : ℕ} (j : Fin r) : Vertex r l := Sum.inr (j,right0)
theorem leafEmbed_injective {r l : ℕ} : Function.Injective (@leafEmbed r l) :=
  fun i j h => congrArg Prod.fst (Sum.inr.inj h)

def leftLeaves (r l : ℕ) : Finset (Vertex r l) :=
  (Finset.univ.filter (fun j : Fin r => j.val<hubP r)).image leafEmbed

def rightLeaves (r l : ℕ) : Finset (Vertex r l) :=
  (Finset.univ.filter (fun j : Fin r => hubP r≤j.val)).image leafEmbed

theorem path_not_leftLeaf {r l : ℕ} (u : Fin l) :
    Sum.inl u∉leftLeaves r l := by simp [leftLeaves,leafEmbed]
theorem path_not_rightLeaf {r l : ℕ} (u : Fin l) :
    Sum.inl u∉rightLeaves r l := by simp [rightLeaves,leafEmbed]

@[simp] theorem mem_leftLeaves {r l : ℕ} (j : Fin r) (v : CVertex) :
    Sum.inr (j,v)∈leftLeaves r l ↔ j.val<hubP r ∧ v=right0 := by
  simp [leftLeaves,leafEmbed,eq_comm,and_comm]

@[simp] theorem mem_rightLeaves {r l : ℕ} (j : Fin r) (v : CVertex) :
    Sum.inr (j,v)∈rightLeaves r l ↔ hubP r≤j.val ∧ v=right0 := by
  simp [rightLeaves,leafEmbed,eq_comm,and_comm]

theorem leftLeaves_card (r l : ℕ) (hr : 2≤r) : (leftLeaves r l).card=hubP r := by
  unfold leftLeaves
  rw [Finset.card_image_of_injective _ leafEmbed_injective]
  let p : Fin r := ⟨hubP r,by unfold hubP; omega⟩
  have he : (Finset.univ.filter (fun j : Fin r => j.val<hubP r))=Finset.Iio p := by
    ext x; simp [p]; rfl
  rw [he,Fin.card_Iio]

theorem rightLeaves_card (r l : ℕ) (hr : 2≤r) : (rightLeaves r l).card=hubQ r := by
  have h := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin r))) (p:=fun j => j.val<hubP r)
  have he : (Finset.univ.filter (fun j : Fin r => ¬j.val<hubP r))=
      Finset.univ.filter (fun j : Fin r => hubP r≤j.val) := by
    ext j; simp
  rw [he,Finset.card_univ,Fintype.card_fin] at h
  have h1 := leftLeaves_card r l hr
  unfold leftLeaves at h1
  unfold rightLeaves
  rw [Finset.card_image_of_injective _ leafEmbed_injective]
  rw [Finset.card_image_of_injective _ leafEmbed_injective] at h1
  have hpq := hub_split r
  omega

def hubCenterL (r l : ℕ) (hl : 0<l) : Vertex r l := Sum.inl (pathVertex0 l hl)
def hubCenterR (r l : ℕ) (hl : 0<l) : Vertex r l := Sum.inl (pathVertexLast l hl)

/-- The added adjacency of the conjectured graph is exactly the two
hub-star matrices on the same vertex type. -/
theorem hub_matrix_split (r l : ℕ) (hl : 0<l) :
    graphMatrix (hubGraph r l)=graphMatrix (baseGraph r l)+
      starMatrix (hubCenterL r l hl) (leftLeaves r l)+
      starMatrix (hubCenterR r l hl) (rightLeaves r l) := by
  ext u v
  rcases u with u|⟨i,u⟩ <;> rcases v with v|⟨j,v⟩
  · simp [graphMatrix,hubGraph,hubAdj,baseGraph,baseAdj,hubLinkAdj,
      starMatrix,path_not_leftLeaf,path_not_rightLeaf] <;> split_ifs <;> simp_all
  · simp only [graphMatrix,hubGraph,hubAdj,baseGraph,baseAdj,hubLinkAdj,false_or,
      Matrix.add_apply,starMatrix,hubCenterL,hubCenterR,Sum.inl.injEq,Sum.inr_ne_inl,
      false_and,if_false,zero_add,add_zero,mem_leftLeaves,mem_rightLeaves]
    have hL : u=pathVertex0 l hl ↔ u.val=0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact Fin.ext h
    have hR : u=pathVertexLast l hl ↔ u.val+1=l := by
      constructor
      · intro h; rw [h]; simp [pathVertexLast]; omega
      · intro h; apply Fin.ext; simp [pathVertexLast]; omega
    by_cases h : j.val<hubP r
    · have h' : ¬hubP r≤j.val := by omega
      simp [h,h',hL,hR,and_comm] <;> split_ifs <;> simp_all
    · have h' : hubP r≤j.val := by omega
      simp [h,h',hL,hR,and_comm] <;> split_ifs <;> simp_all
  · simp only [graphMatrix,hubGraph,hubAdj,baseGraph,baseAdj,hubLinkAdj,false_or,
      Matrix.add_apply,starMatrix,hubCenterL,hubCenterR,Sum.inl.injEq,Sum.inr_ne_inl,
      false_and,if_false,zero_add,add_zero,mem_leftLeaves,mem_rightLeaves]
    have hL : v=pathVertex0 l hl ↔ v.val=0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact Fin.ext h
    have hR : v=pathVertexLast l hl ↔ v.val+1=l := by
      constructor
      · intro h; rw [h]; simp [pathVertexLast]; omega
      · intro h; apply Fin.ext; simp [pathVertexLast]; omega
    by_cases h : i.val<hubP r
    · have h' : ¬ (hubP r ≤ i.val) := by omega
      simp [h,h',hL,hR,and_comm] <;> split_ifs <;> simp_all
    · have h' : hubP r ≤ i.val := by omega
      simp [h,h',hL,hR,and_comm] <;> split_ifs <;> simp_all
  · by_cases h : i=j ∧ cycleAdj u v <;>
      simp [graphMatrix,hubGraph,hubAdj,baseGraph,baseAdj,hubLinkAdj,starMatrix,hubCenterL,hubCenterR,h]

/-- The sublinear upper bound for the actual conjectured graph. -/
theorem hub_energy_upper (r l : ℕ) (hr : 2≤r) (hl : 0<l) :
    graphEnergy (hubGraph r l)≤8*r+graphEnergy (pathGraph l)+
      2*Real.sqrt (hubP r)+2*Real.sqrt (hubQ r) := by
  let A := graphMatrix (baseGraph r l)
  let L := starMatrix (hubCenterL r l hl) (leftLeaves r l)
  let R := starMatrix (hubCenterR r l hl) (rightLeaves r l)
  have hA := graphMatrix_hermitian (baseGraph r l)
  have hL := starMatrix_hermitian (hubCenterL r l hl) (leftLeaves r l)
  have hR := starMatrix_hermitian (hubCenterR r l hl) (rightLeaves r l)
  have hEq : graphEnergy (hubGraph r l)=energy (A+L+R)
      (hermitian_add' (hermitian_add' hA hL) hR) :=
    energy_congr _ _ (hub_matrix_split r l hl)
  have h1 := energy_triangle A L hA hL (hermitian_add' hA hL)
  have h2 := energy_triangle (A+L) R (hermitian_add' hA hL) hR
    (hermitian_add' (hermitian_add' hA hL) hR)
  have hl' : energy L hL≤2*Real.sqrt (hubP r) := by
    simpa [L,leftLeaves_card r l hr] using star_energy_upper (hubCenterL r l hl) (leftLeaves r l)
  have hr' : energy R hR≤2*Real.sqrt (hubQ r) := by
    simpa [R,rightLeaves_card r l hr] using star_energy_upper (hubCenterR r l hl) (rightLeaves r l)
  have hbase : energy A hA=8*r+graphEnergy (pathGraph l) := base_energy r l
  linarith

#print axioms graphEnergy_cycle
#print axioms base_energy
#print axioms hub_matrix_split
#print axioms hub_energy_upper
end
end ACH
