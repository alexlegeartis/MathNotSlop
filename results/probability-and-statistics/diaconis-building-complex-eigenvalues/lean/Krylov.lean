import GraphProjection
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace DB
open Function Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def supportList : List State := (List.finRange 315).filter (fun i=>decide (∃c:Choice,fresidue c i))

theorem support_exact : (List.finRange 45).map fein=supportList := by decide
theorem support_chain : List.IsChain (·<·) ((List.finRange 45).map fein) := by decide
theorem support_inj : Injective fein := by
  have hp:List.Pairwise (·<·) ((List.finRange 45).map fein):=List.isChain_iff_pairwise.mp support_chain
  have hn:((List.finRange 45).map fein).Nodup:=hp.imp (fun h=>ne_of_lt h)
  intro i j h
  have he:((List.finRange 45).map fein)[i.val]'(by simp)=((List.finRange 45).map fein)[j.val]'(by simp):=by simpa using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 he)

theorem mem_support (i:State) : (∃ e:EState,fein e=i) ↔ ∃ c:Choice,residue c i := by
  have he:i∈(List.finRange 45).map fein ↔ i∈supportList:=by rw [support_exact]
  simpa [supportList,List.mem_filter,fast_residue_eq] using he

theorem projection_in_support (i:State) (c:Choice) : ∃e:EState,fein e=fpr i c :=
  (mem_support _).2 ⟨c,(fast_residue_eq _ _).1 (proj_data i c).1⟩

def eOf (i:State) (c:Choice) : EState := Classical.choose (projection_in_support i c)

theorem eOf_spec (i:State) (c:Choice) : fein (eOf i c)=fpr i c :=
  Classical.choose_spec (projection_in_support i c)

theorem support_projection_data : ∀ i:EState, ∀ c:Choice, fein (fepr i c)=fpr (fein i) c := by decide
theorem support_projection (i:EState) (c:Choice) : eOf (fein i) c=fepr i c :=
  support_inj ((eOf_spec _ _).trans (support_projection_data _ _).symm)

def vpos : List FlagMask := [⟨3,195,15555⟩,⟨3,3075,3855⟩,⟨3,3075,15555⟩,⟨3,3075,52275⟩,⟨3,12291,15555⟩,⟨65,195,15555⟩,⟨129,195,15555⟩,⟨4097,12291,15555⟩,⟨8193,12291,15555⟩]
def vneg : List FlagMask := [⟨5,85,255⟩,⟨9,36873,61455⟩,⟨17,85,255⟩,⟨65,85,255⟩,⟨4097,36873,61455⟩,⟨32769,36873,61455⟩]

theorem initial_column : ∀ i:EState, fcol 0 i=(if vpos.contains (fflag (fein i)) then 1 else if vneg.contains (fflag (fein i)) then -1 else 0) := by decide

theorem col_recurrence_data : ∀ k:Fin 5,∀ i:EState,
  fcol k.succ i=fcol k.castSucc (fepr i 0)+fcol k.castSucc (fepr i 1)+fcol k.castSucc (fepr i 2)+fcol k.castSucc (fepr i 3) := by decide

theorem col_relation_data : ∀ i:EState, fcol 5 i-6*fcol 4 i+8*fcol 3 i+4*fcol 2 i-7*fcol 1 i+2*fcol 0 i=0 := by decide

def row : Fin 5 → EState := ![0,1,5,6,17]
def minor : Fin 5 → Fin 5 → Int := ![![1,0,2,6,22],![1,0,0,4,18],![-1,0,1,4,17],![0,-1,0,-1,2],![1,1,2,5,16]]
def dual : Fin 5 → Fin 5 → Int := ![![8,16,-40,12,12],![-102,24,16,18,94],![0,-38,0,38,38],![70,-12,-8,-66,-66],![-16,6,4,14,14]]
theorem minor_data : ∀ i j:Fin 5, fcol j.castSucc (row i)=minor i j := by decide
theorem inverse_data : ∀ i j:Fin 5,
    (dual i 0*minor 0 j+dual i 1*minor 1 j+dual i 2*minor 2 j+dual i 3*minor 3 j+dual i 4*minor 4 j)=(if i=j then 76 else 0) := by decide

/-- Four times the restricted transition operator. -/
def M (f:EState→ℂ) : EState→ℂ := fun i=>∑ c:Choice,f (fepr i c)
def cCol (k:Fin 6) : EState→ℂ := fun i=>(fcol k i:ℂ)

theorem M_add (f g:EState→ℂ) (i:EState) : M (f+g) i=M f i+M g i := by simp [M,sum_add_distrib]
theorem M_smul (a:ℂ) (f:EState→ℂ) (i:EState) : M (fun j=>a*f j) i=a*M f i := by simp [M,mul_sum]
theorem M_col (k:Fin 5) (i:EState) : M (cCol k.castSucc) i=cCol k.succ i := by
  have hd:=col_recurrence_data k i
  simp only [M,cCol,Fin.sum_univ_four]
  norm_cast
  simpa only [add_assoc] using hd.symm

theorem col_quintic (i:EState) :
  cCol 5 i-6*cCol 4 i+8*cCol 3 i+4*cCol 2 i-7*cCol 1 i+2*cCol 0 i=0 := by
  unfold cCol
  exact_mod_cast col_relation_data i

def dualEval (k:Fin 5) (f:EState→ℂ) : ℂ := ∑ i:Fin 5,(dual k i:ℂ)*f (row i)

theorem dualEval_col (k j:Fin 5) :
    dualEval k (cCol j.castSucc)=(if k=j then 76 else 0) := by
  classical
  have hd:=inverse_data k j
  simp only [dualEval,cCol,minor_data,Fin.sum_univ_succ (n:=4),Fin.sum_univ_four]
  change ((dual k 0:ℂ)*(minor 0 j:ℂ) + ((dual k 1:ℂ)*(minor 1 j:ℂ) +
    (dual k 2:ℂ)*(minor 2 j:ℂ) + (dual k 3:ℂ)*(minor 3 j:ℂ)+(dual k 4:ℂ)*(minor 4 j:ℂ)))=_
  split_ifs at hd ⊢ <;> norm_cast <;> simpa only [add_assoc] using hd

theorem dualEval_add (k:Fin 5) (f g:EState→ℂ) :
    dualEval k (f+g)=dualEval k f+dualEval k g := by
  simp [dualEval,mul_add,sum_add_distrib]

theorem dualEval_smul (k:Fin 5) (a:ℂ) (f:EState→ℂ) :
    dualEval k (fun j=>a*f j)=a*dualEval k f := by
  unfold dualEval
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

end
end DB
