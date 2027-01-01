import Core
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Lattice.Fold

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι : Type*} [LinearOrder ι]
def graph (d : ℕ) (w : ι→ℝ) (γ : ι→Fin d→ι) (a : E ι) : ℝ :=
  ∑ β ∈ support a, val a β * w β * ∏ j, val a (γ β j)

def tuples (A : Finset ι) (β : ι) (d : ℕ) : Finset (Fin d → Iic β) :=
  Fintype.piFinset (fun _ => A.subtype (· ≤ β))
lemma tuples_mem (A : Finset ι) (β : ι) (d : ℕ) (v : Fin d → Iic β) :
    v ∈ tuples A β d ↔ ∀ j, (v j).val ∈ A := by
  unfold tuples
  exact Fintype.mem_piFinset.trans (forall_congr' fun j => Finset.mem_subtype)

/-- Every positive-degree coordinate monomial is put in max-first form:
one factor at β and d factors at indices ≤β. -/
def HPoly (d : ℕ) (c : (β : ι) → (Fin d → Iic β) → ℝ) (a : E ι) : ℝ :=
  ∑ β ∈ support a, val a β *
    ∑ v ∈ tuples (support a) β d, c β v * ∏ j, val a (v j).val

def tupleCode (hc : ∀ β : ι, Countable (Iic β)) (d : ℕ) (β : ι) :
    (Fin d → Iic β) ↪ ℕ := by
  letI : Countable (Iic β) := hc β
  exact ⟨(Countable.exists_injective_nat (Fin d→Iic β)).choose,
    (Countable.exists_injective_nat (Fin d→Iic β)).choose_spec⟩

def tupleDecode (hc : ∀ β : ι, Countable (Iic β)) (d : ℕ) (β : ι) (k : ℕ) :
    Fin d → Iic β := by
  letI : Nonempty (Fin d→Iic β) := ⟨fun _ => ⟨β,le_rfl⟩⟩
  exact Function.invFun (tupleCode hc d β) k

lemma decode_code (hc : ∀ β : ι, Countable (Iic β)) (d : ℕ) (β : ι) (v : Fin d → Iic β) :
    tupleDecode hc d β (tupleCode hc d β v) = v := by
  unfold tupleDecode
  exact Function.leftInverse_invFun (tupleCode hc d β).injective v

def wCode (hc : ∀ β : ι, Countable (Iic β)) (d : ℕ)
    (c : (β : ι)→(Fin d→Iic β)→ℝ) (k : ℕ) (β : ι) : ℝ :=
  if tupleCode hc d β (tupleDecode hc d β k) = k then c β (tupleDecode hc d β k) else 0

def γCode (hc : ∀ β : ι, Countable (Iic β)) (d k : ℕ) (β : ι) (j : Fin d) : ι :=
  (tupleDecode hc d β k j).val

lemma zero_off_support (a : E ι) (i : ι) (hi : i ∉ support a) : val a i = 0 := by
  exact Finsupp.notMem_support_iff.mp hi

lemma graph_sum_exact (hc : ∀ β : ι, Countable (Iic β)) (d : ℕ)
    (c : (β : ι)→(Fin d→Iic β)→ℝ) (A : Finset ι) :
    ∃ N, ∀ n ≥ N, ∀ a : E ι, support a = A →
      ∑ k ∈ Finset.range n, graph d (wCode hc d c k) (γCode hc d k) a = HPoly d c a := by
  classical
  let N := A.sup (fun β => (tuples A β d).sup (tupleCode hc d β) + 1)
  refine ⟨N,fun n hn a ha => ?_⟩
  unfold graph HPoly
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hb
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  let T := tuples A β d
  let f : ℕ → ℝ := fun k => wCode hc d c k β * ∏ j, val a (γCode hc d k β j)
  have hins : T.map (tupleCode hc d β) ⊆ Finset.range n := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hk
    apply Finset.mem_range.mpr
    have H := Finset.le_sup (f:=tupleCode hc d β) hv
    have H' := Finset.le_sup (f:=fun β => (tuples A β d).sup (tupleCode hc d β) + 1)
      (show β∈A by simpa [ha] using hb)
    change (T.sup (tupleCode hc d β)) + 1 ≤ N at H'
    omega
  have hoff : ∀ k ∈ Finset.range n, k ∉ T.map (tupleCode hc d β) → f k = 0 := by
    intro k hk hnot
    unfold f wCode
    split_ifs with h
    · have hnot' : tupleDecode hc d β k ∉ T := by
        intro hv
        apply hnot
        exact Finset.mem_map.mpr ⟨_,hv,h⟩
      have hh := (tuples_mem A β d (tupleDecode hc d β k)).not.mp hnot'
      push_neg at hh
      obtain ⟨j,hj⟩ := hh
      have hzero : val a (γCode hc d k β j) = 0 := by
        apply zero_off_support
        simpa [γCode,ha] using hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero,mul_zero]
    · simp
  calc
    _ = ∑ k ∈ Finset.range n, f k := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k ∈ T.map (tupleCode hc d β), f k := (Finset.sum_subset hins hoff).symm
    _ = ∑ v ∈ T, c β v * ∏ j, val a (v j).val := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro v hv
      simp [f,wCode,γCode,decode_code]
    _ = _ := by rw [ha]
end
end Mykh
