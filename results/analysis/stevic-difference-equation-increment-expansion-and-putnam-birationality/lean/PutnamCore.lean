import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace Stevic
namespace Putnam
variable {ι R : Type*} [Fintype ι] [CommRing R]

def tot (A : R) (v : ι→R) : R := A+∑ i, v i
def lead (b : Bool) (p q : Option ι) (v : ι→R) : R :=
  match p,q with
  | none,some i => v i
  | some i,none => v i
  | some _,some _ => if b then 1 else 0
  | none,none => 0
def rest (A : R) (p q : Option ι) (v : ι→R) : R :=
  match p,q with
  | none,some i => tot A v-v i
  | some i,none => tot A v-v i
  | some i,some j => tot A v-v i-v j+v i*v j
  | none,none => tot A v

def delta (A : R) (b : Bool) (p q r s : Option ι) (v : ι→R) :=
  lead b p q v*rest A r s v-rest A p q v*lead b r s v

theorem lead_comm (b : Bool) (p q : Option ι) (v : ι→R) :
    lead b p q v=lead b q p v := by cases p <;> cases q <;> rfl
theorem rest_comm (A : R) (p q : Option ι) (v : ι→R) :
    rest A p q v=rest A q p v := by cases p <;> cases q <;> simp [rest] <;> ring

theorem delta_comm_left (A : R) (b : Bool) (p q r s : Option ι) (v : ι→R) :
    delta A b p q r s v=delta A b q p r s v := by
  unfold delta
  rw [lead_comm b p q,rest_comm A p q]
theorem delta_comm_right (A : R) (b : Bool) (p q r s : Option ι) (v : ι→R) :
    delta A b p q r s v=delta A b p q s r v := by
  unfold delta
  rw [lead_comm b r s,rest_comm A r s]
theorem delta_swap (A : R) (b : Bool) (p q r s : Option ι) (v : ι→R) :
    delta A b p q r s v= -delta A b r s p q v := by unfold delta; ring

variable [DecidableEq ι]

def base (b : Bool) : Finset (Option ι) := if b then univ else univ.erase none

def raw (A : R) (b : Bool) (p q : Option ι) (u : Option ι→R) :=
  A+(∑ i ∈ ((base b).erase p).erase q,u i)+u p*u q

theorem raw_comm (A : R) (b : Bool) (p q : Option ι) (u : Option ι→R) :
    raw A b p q u=raw A b q p u := by unfold raw; rw [erase_right_comm,mul_comm (u p)]

theorem raw_pos {A : ℝ} (hA : 0≤A) (b : Bool) (p q : Option ι) (u : Option ι→ℝ)
    (hu : ∀ i,0<u i) : 0<raw A b p q u := by
  unfold raw
  exact add_pos_of_nonneg_of_pos (add_nonneg hA (sum_nonneg (fun i hi=>(hu i).le))) (mul_pos (hu p) (hu q))

lemma raw_eq_if (A : R) (b : Bool) (p q : Option ι) (u : Option ι→R) :
    raw A b p q u=A+(∑ i : Option ι, if (b=true ∨ i≠none) ∧ i≠p ∧ i≠q then u i else 0)+u p*u q := by
  unfold raw
  congr 2
  rw [←sum_filter]
  congr 1
  ext i
  cases b <;> simp [base,and_assoc,and_left_comm,and_comm]

lemma raw_eq (A : R) (b : Bool) {p q : Option ι} (hpq : p≠q) (z : R) (v : ι→R) :
    raw A b p q (fun o=>o.elim z v)=lead b p q v*z+rest A p q v := by
  rw [raw_eq_if,Fintype.sum_option]
  cases p with
  | none =>
    cases q with
    | none => exact (hpq rfl).elim
    | some j =>
      have hsum : (∑ i : ι, if i≠j then v i else 0)=(∑ i,v i)-v j := by
        rw [←sum_filter,show (univ.filter fun i : ι => i≠j)=univ.erase j by ext; simp]
        exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ j))
      simp only [ne_eq,ite_not] at hsum
      simp [lead,rest,tot,hsum]
      ring
  | some i =>
    cases q with
    | none =>
      have hsum : (∑ j : ι, if j≠i then v j else 0)=(∑ j,v j)-v i := by
        rw [←sum_filter,show (univ.filter fun j : ι => j≠i)=univ.erase i by ext; simp]
        exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
      simp only [ne_eq,ite_not] at hsum
      simp [lead,rest,tot,hsum]
      ring
    | some j =>
      have hij : i≠j := fun e=>hpq (congrArg some e)
      have hsum : (∑ k : ι, if k≠i ∧ k≠j then v k else 0)=(∑ k,v k)-v i-v j := by
        rw [←sum_filter,show (univ.filter fun k : ι => k≠i ∧ k≠j)=(univ.erase i).erase j by ext; simp [and_comm,and_left_comm]]
        have h1 := sum_erase_add (s:=univ) v (mem_univ i)
        have h2 := sum_erase_add (s:=univ.erase i) v (show j∈univ.erase i by simp [Ne.symm hij])
        rw [←h1,←h2]
        ring
      cases b <;> simp [lead,rest,tot,hsum] <;> ring

lemma one_missing {i j k l : ι} (hkl : k≠l)
    (h : ({some i,some j} : Finset (Option ι)) ≠ {some k,some l}) :
    ¬ ((k=i ∨ k=j) ∧ (l=i ∨ l=j)) := by
  rintro ⟨hk,hl⟩
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
  · exact hkl rfl
  · exact h rfl
  · apply h
    ext x; simp [or_comm]
  · exact hkl rfl

theorem witness_none {A : ℝ} (hA : 0≤A) (b : Bool) (i : ι) {r s : Option ι}
    (hrs : r≠s) (hne : ({none,some i}:Finset (Option ι))≠{r,s}) :
    ∃ v : ι→ℝ, delta A b none (some i) r s v≠0 := by
  let v : ι→ℝ := fun j=>if j=i then 2 else 1
  have vi : v i=2 := by simp [v]
  have hnon (j : ι) : 0≤v j := by dsimp [v]; split <;> norm_num
  have htot : 2≤tot A v := by
    have H := single_le_sum (f:=v) (fun j hj=>hnon j) (mem_univ i)
    unfold tot; linarith
  refine ⟨v,?_⟩
  cases r with
  | none =>
    cases s with
    | none => exact (hrs rfl).elim
    | some j =>
      have hji : j≠i := by intro e; subst j; exact hne rfl
      simp [delta,lead,rest,vi,v,hji]
      change 2*(tot A v-1)-(tot A v-2) ≠0
      linarith
  | some j =>
    cases s with
    | none =>
      have hji : j≠i := by
        intro e; subst j
        apply hne; ext x; simp [or_comm]
      simp [delta,lead,rest,vi,v,hji]
      change 2*(tot A v-1)-(tot A v-2) ≠0
      linarith
    | some k =>
      have hjk : j≠k := fun e=>hrs (congrArg some e)
      have hv : tot A v-v j-v k+v j*v k=tot A v-1 := by
        by_cases hj : j=i
        · have hk : k≠i := by intro e; exact hjk (hj.trans e.symm)
          simp [v,hj,hk]; ring
        · by_cases hk : k=i <;> simp [v,hj,hk] <;> ring
      simp only [delta,lead,rest]
      rw [vi,hv]
      cases b <;> simp <;> linarith

theorem witness_free {A : ℝ} (i j k l : ι)
    (hkl : k≠l) (hne : ({some i,some j}:Finset (Option ι))≠{some k,some l}) :
    ∃ v : ι→ℝ, delta A true (some i) (some j) (some k) (some l) v≠0 := by
  let v : ι→ℝ := fun t=>if t=i ∨ t=j then 2 else 1
  have hi : v i=2 := by simp [v]
  have hj : v j=2 := by simp [v]
  have hn := one_missing hkl hne
  have hv : tot A v-v k-v l+v k*v l=tot A v-1 := by
    by_cases hk : k=i ∨ k=j
    · have hl : ¬ (l=i ∨ l=j) := fun h=>hn ⟨hk,h⟩
      simp [v,hk,hl]; ring
    · by_cases hl : l=i ∨ l=j <;> simp [v,hk,hl] <;> ring
  refine ⟨v,?_⟩
  simp only [delta,lead,rest]
  rw [hi,hj,hv]
  simp
  ring_nf
  norm_num

theorem witness {A : ℝ} (hA : 0≤A) (b : Bool) {p q r s : Option ι}
    (hpq : p≠q) (hrs : r≠s) (hne : ({p,q}:Finset (Option ι))≠{r,s})
    (heff : b=true ∨ p=none ∨ q=none ∨ r=none ∨ s=none) :
    ∃ v : ι→ℝ, delta A b p q r s v≠0 := by
  have swapPair (a c : Option ι) : ({a,c}:Finset (Option ι))={c,a} := by ext; simp [or_comm]
  cases p with
  | none =>
    cases q with
    | none => exact (hpq rfl).elim
    | some i => exact witness_none hA b i hrs hne
  | some i =>
    cases q with
    | none =>
      have hneq : ({none,some i}:Finset (Option ι))≠{r,s} := by rwa [swapPair]
      obtain ⟨v,hv⟩ := witness_none hA b i hrs hneq
      exact ⟨v,by rwa [delta_comm_left]⟩
    | some j =>
      cases r with
      | none =>
        cases s with
        | none => exact (hrs rfl).elim
        | some k =>
          obtain ⟨v,hv⟩ := witness_none hA b k hpq hne.symm
          exact ⟨v,by rw [delta_swap]; exact neg_ne_zero.mpr hv⟩
      | some k =>
        cases s with
        | none =>
          have hneq : ({none,some k}:Finset (Option ι))≠{some i,some j} := by rw [swapPair]; exact hne.symm
          obtain ⟨v,hv⟩ := witness_none hA b k hpq hneq
          exact ⟨v,by rw [delta_swap,delta_comm_left]; exact neg_ne_zero.mpr hv⟩
        | some l =>
          have hb : b=true := by simpa using heff
          subst b
          exact witness_free (A:=A) i j k l (fun e=>hrs (congrArg some e)) hne

end Putnam
end Stevic
