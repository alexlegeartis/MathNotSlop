import Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators
namespace PDG
open Finset

def M (k h:ℕ):ℕ:=∑ j∈range (h+1), k^j
abbrev Color (k h:ℕ):=Fin (M k h)
abbrev Vertex (k h:ℕ):=(j:Fin h)→{T:Finset (Color k h)//T.card=k^j.val}

def level {k h:ℕ} (u:Vertex k h) (j:ℕ):Finset (Color k h):=
  if H:j<h then (u ⟨j,H⟩).val else ∅

@[simp] lemma level_of_lt {k h:ℕ} (u:Vertex k h) (j:ℕ) (H:j<h):
    level u j=(u ⟨j,H⟩).val:=by simp [level,H]

lemma level_card {k h:ℕ} (u:Vertex k h) {j:ℕ} (H:j<h):
    (level u j).card=k^j:=by rw [level_of_lt _ _ H];exact (u ⟨j,H⟩).property

lemma pow_le_M {k h j:ℕ} (H:j≤h):k^j≤M k h:=by
  unfold M
  exact Finset.single_le_sum (f:=fun i:ℕ=>k^i) (fun _ _=>Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

lemma M_eq (k h:ℕ):M k h=1+k*(∑ j∈range h,k^j):=by
  unfold M
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp [pow_succ',Nat.add_comm]

/-- The color list rule, with the singleton zeroth list as the vertex's color. -/
def arc {k h:ℕ} (u v:Vertex k h):Prop:=
  (∀j:ℕ,j+1<h→level v j⊆level u (j+1)) ∧
  (∀j:ℕ,j<h→Disjoint (level u 0) (level v j))

def unionLevel {k h:ℕ} (X:Finset (Vertex k h)) (j:ℕ):Finset (Color k h):=
  X.biUnion (fun v=>level v j)

def allColors {k h:ℕ} (X:Finset (Vertex k h)):Finset (Color k h):=
  (Finset.range h).biUnion (unionLevel X)

lemma unionLevel_card {k h:ℕ} (X:Finset (Vertex k h)) {j:ℕ} (H:j<h):
    (unionLevel X j).card≤X.card*k^j:=by
  unfold unionLevel
  calc
    _≤∑v∈X,(level v j).card:=Finset.card_biUnion_le
    _=X.card*k^j:=by simp [level_card _ H]

lemma allColors_card {k h:ℕ} (X:Finset (Vertex k h)) (hk:X.card≤k):
    (allColors X).card<M k h:=by
  calc
    (allColors X).card≤∑ j∈range h,(unionLevel X j).card:=Finset.card_biUnion_le
    _≤∑j∈range h,k*k^j:=Finset.sum_le_sum (fun j hj=>(unionLevel_card X (Finset.mem_range.mp hj)).trans
      (Nat.mul_le_mul_right _ hk))
    _=k*(∑j∈range h,k^j):=(Finset.mul_sum ..).symm
    _<M k h:=by rw [M_eq];omega

/-- All sets of at most k vertices have a common predecessor. -/
theorem lists_dom {k h:ℕ} (hk:2≤k) (hh:1≤h):SmallDom (arc (k:=k) (h:=h)) k:=by
  classical
  intro X _ hX
  obtain ⟨c,_,hc⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (t:=(Finset.univ:Finset (Color k h))) (by simpa using allColors_card X hX)
  have filler:∀j:Fin h,0<j.val→∃ L:Finset (Color k h),
     unionLevel X (j.val-1)⊆L∧L.card=k^j.val:=by
    intro j hj
    have E:(j.val-1)+1=j.val:=by omega
    have B:(unionLevel X (j.val-1)).card≤k^j.val:=by
      calc
        _≤X.card*k^(j.val-1):=unionLevel_card _ (by have :=j.isLt;omega)
        _≤k*k^(j.val-1):=Nat.mul_le_mul_right _ hX
        _=k^j.val:=by rw [←pow_succ',E]
    obtain ⟨L,hsub,_,hcard⟩:=Finset.exists_subsuperset_card_eq
      (t:=Finset.univ) (Finset.subset_univ _) B (by simpa using pow_le_M (k:=k) (h:=h) (j.isLt.le))
    exact ⟨L,hsub,hcard⟩
  have all:∀j:Fin h,∃ L:Finset (Color k h),
      L.card=k^j.val ∧ (if j.val=0 then L={c} else unionLevel X (j.val-1)⊆L):=by
    intro j
    by_cases hj:j.val=0
    · exact ⟨{c},by simp [hj],by simp [hj]⟩
    · obtain ⟨L,hsub,hcard⟩:=filler j (by omega)
      exact ⟨L,hcard,by simp [hj,hsub]⟩
  choose L hL hchoice using all
  let u:Vertex k h:=fun j=>⟨L j,hL j⟩
  have u0:level u 0={c}:=by
    rw [level_of_lt _ _ (by omega)]
    simpa [u] using hchoice ⟨0,by omega⟩
  refine ⟨u,fun v hv=>⟨?_,?_⟩⟩
  · intro j hj a ha
    rw [level_of_lt _ _ hj]
    change a∈L ⟨j+1,hj⟩
    have B:unionLevel X j⊆L ⟨j+1,hj⟩:=by simpa using hchoice ⟨j+1,hj⟩
    exact B (Finset.mem_biUnion.mpr ⟨v,hv,ha⟩)
  · intro j hj
    rw [u0,Finset.disjoint_singleton_left]
    intro H
    exact hc (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
      Finset.mem_biUnion.mpr ⟨v,hv,H⟩⟩)

lemma propagate {k h:ℕ} (f:ℕ→Vertex k h) (s j:ℕ)
    (E:∀i<s,arc (f i) (f (i+1))) (H:j+s<h):
    level (f s) j⊆level (f 0) (j+s):=by
  induction s generalizing j with
  | zero=>simp
  | succ s ih=>
    have L:level (f (s+1)) j⊆level (f s) (j+1):=(E s (by omega)).1 j (by omega)
    have F:level (f s) (j+1)⊆level (f 0) ((j+1)+s):=
      ih (j+1) (fun i hi=>E i (by omega)) (by omega)
    simpa [show j+(s+1)=(j+1)+s by omega] using L.trans F

/-- No positive closed walk has length at most h. -/
theorem lists_girth {k h:ℕ} (hh:1≤h):NoShortWalk (arc (k:=k) (h:=h)) h:=by
  intro n hn hnh C
  obtain ⟨u,f,hf0,hfn,hf⟩:=C
  let s:=n-1
  have hs:s<h:=by dsimp [s];omega
  have Hprop:level (f s) 0⊆level (f 0) s:=by
    simpa using propagate f s 0 (fun i hi=>hf i (by dsimp [s] at hi;omega)) (by simpa using hs)
  have E:s+1=n:=by dsimp [s];omega
  have B:arc (f s) (f 0):=by rw [hf0,←hfn,←E];exact hf s (by omega)
  have dis:=B.2 s hs
  have Hnon:(level (f s) 0).Nonempty:=Finset.card_pos.mp (by rw [level_card _ (by omega : 0<h)];simp)
  obtain ⟨c,hc⟩:=Hnon
  exact Finset.disjoint_left.mp dis hc (Hprop hc)

def N (k h:ℕ):ℕ:=∏j∈range h,(M k h).choose (k^j)

lemma card_vertex (k h:ℕ): Fintype.card (Vertex k h)=N k h:=by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_finset_len,Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun j=>(M k h).choose (k^j)) h

end PDG
