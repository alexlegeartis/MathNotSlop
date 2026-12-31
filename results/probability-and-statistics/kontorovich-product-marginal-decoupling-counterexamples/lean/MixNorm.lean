import MixLocal
import Mathlib.Data.Finset.Max
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

/-- All values in the source's maximization over histories, including
identical histories, using the genuine suffix distributions. -/
def etaValues {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun hk : BlockWord m×BlockWord m=>SameBefore i hk.1 hk.2)).image
    (fun hk=>sourceEtaRaw w i j hk.1 hk.2)

theorem eta_mem {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (t : ℝ) :
    t∈etaValues w i j↔∃h k,SameBefore i h k∧sourceEtaRaw w i j h k=t := by
  classical
  unfold etaValues
  simp [Finset.mem_image]

theorem etaValues_nonempty {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) :
    (etaValues w i j).Nonempty := by
  let h : BlockWord m:=fun _=>nilPair
  exact ⟨sourceEtaRaw w i j h h,(eta_mem w i j _).2 ⟨h,h,fun _ _=>rfl,rfl⟩⟩

def etaBar {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) : ℝ :=
  (etaValues w i j).max' (etaValues_nonempty w i j)

theorem etaBar_different_block {m : ℕ} (i j : Coord m) (hij : i.1<j.1) :
    etaBar (mu m) i j=0 := by
  unfold etaBar
  apply (Finset.max'_eq_iff _ _ _).2
  let h : BlockWord m := fun _=>nilPair
  refine ⟨(eta_mem _ _ _ _).2 ⟨h,h,fun _ _=>rfl,raw_different_block i j hij h h⟩,?_⟩
  intro t ht
  obtain ⟨x,y,hxy,he⟩ := (eta_mem _ _ _ _).1 ht
  rw [←he,raw_different_block i j hij]

/-- Attainment of the nonzero TV maximum with a single first-bit change.
All earlier conditioning coordinates are literally identical. -/
theorem sameBefore_witness {m : ℕ} (r : Fin m) :
    ∃h k : BlockWord m,SameBefore (r,false) h k ∧ (h r).1=false ∧ (k r).1=true := by
  let h : BlockWord m := fun _=>nilPair
  let k := Function.update h r (true,false)
  refine ⟨h,k,?_,rfl,by simp [k]⟩
  rintro ⟨s,b⟩ hs
  have hne : s≠r := by
    intro he; subst s
    cases b <;> simp [num] at hs
  simp [bit,h,k,Function.update_of_ne hne]

theorem etaBar_same_block {m : ℕ} (r : Fin m) :
    etaBar (mu m) (r,false) (r,true)=1/2 := by
  unfold etaBar
  apply (Finset.max'_eq_iff _ _ _).2
  refine ⟨?_,?_⟩
  · obtain ⟨h,k,he,hh,hk⟩:=sameBefore_witness r
    apply (eta_mem _ _ _ _).2
    exact ⟨h,k,he,by rw [raw_same_block,hh,hk]; norm_num⟩
  · intro t ht
    obtain ⟨h,k,he,het⟩ := (eta_mem _ _ _ _).1 ht
    rw [←het,raw_same_block]
    split_ifs <;> norm_num

/-- The actual matrix, in the original consecutive coordinate order.
Unit diagonal, zero lower triangle, the maximum conditional suffix TV
in the upper triangle. -/
def delta {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) : ℝ :=
  if i=j then 1 else if num i<num j then etaBar w i j else 0

def rowSum {m : ℕ} (w : Weight (BlockWord m)) (i : Coord m) : ℝ :=
  ∑j,delta w i j

def rows {m : ℕ} (w : Weight (BlockWord m)) : Finset ℝ := by
  classical
  exact insert 1 (Finset.univ.image (rowSum w))

def mixNorm {m : ℕ} (w : Weight (BlockWord m)) : ℝ :=
  (rows w).max' (by simp [rows])

theorem delta_formula {m : ℕ} (i j : Coord m) :
    delta (mu m) i j=(if i=j then 1 else 0)+
      (if i.2=false∧j=(i.1,true) then 1/2 else 0) := by
  by_cases he : i=j
  · subst j
    rcases i with ⟨r,b⟩; cases b <;> simp [delta]
  · by_cases hlt : num i<num j
    · rw [delta,if_neg he,if_pos hlt,if_neg he,zero_add]
      rcases num_order_cases hlt with hdiff|⟨r,hi,hj⟩
      · rw [etaBar_different_block _ _ hdiff]
        have hn : ¬(i.2=false∧j=(i.1,true)) := by
          rintro ⟨h1,h2⟩
          rw [h2] at hdiff
          exact (lt_irrefl _) hdiff
        simp [hn]
      · subst i; subst j
        rw [etaBar_same_block]
        simp
    · rw [delta,if_neg he,if_neg hlt,if_neg he,zero_add]
      have hn : ¬(i.2=false∧j=(i.1,true)) := by
        rintro ⟨h1,h2⟩
        apply hlt
        rcases i with ⟨r,b⟩
        simp at h1
        subst b; subst j
        simp [num]
      simp [hn]

theorem row_formula {m : ℕ} (i : Coord m) :
    rowSum (mu m) i=1+(if i.2=false then 1/2 else 0) := by
  classical
  rcases i with ⟨r,b⟩
  unfold rowSum
  simp_rw [delta_formula,Finset.sum_add_distrib]
  cases b <;> simp [eq_comm]

/-- Exactly the norm in source (3.16), for every positive number of
blocks. The optional inserted row value 1 is already attained by the
last coordinate, and gives a harmless convention at m=0. -/
theorem mixing_norm (m : ℕ) (hm : 0<m) : mixNorm (mu m)=3/2 := by
  classical
  unfold mixNorm
  apply (Finset.max'_eq_iff _ _ _).2
  refine ⟨?_,?_⟩
  · have H : rowSum (mu m) (⟨0,hm⟩,false)=3/2 := by rw [row_formula]; norm_num
    unfold rows
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(⟨0,hm⟩,false),Finset.mem_univ _,H⟩)
  · intro t ht
    unfold rows at ht
    rcases Finset.mem_insert.mp ht with h|h
    · rw [h]; norm_num
    · obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
      rw [←he,row_formula]
      split_ifs <;> norm_num

end
end Kontorovich
