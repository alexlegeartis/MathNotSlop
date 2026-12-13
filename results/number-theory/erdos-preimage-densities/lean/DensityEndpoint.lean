import TailDensity
import PeriodicLimit
import FibreProfile

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def levelCount (f : ℕ → ℕ) (k N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun y => (fibre (Finset.range N) f (y+1)).card = k)).card

noncomputable def shiftActual (x : ℕ) : ℕ := x+1+divisorProfile (x+1) (x+1)
noncomputable def shiftCut (D x : ℕ) : ℕ := x+1+divisorProfile D (x+1)

theorem divisorProfile_bounds {D : ℕ} (hD : 0 < D) (n : ℕ) :
    0 < divisorProfile D n ∧ divisorProfile D n ≤ D := by
  unfold divisorProfile
  have H : 1 ∈ (Finset.range (D+1)).filter (fun d => Powerful d ∧ d ∣ n) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, one_dvd _⟩
    exact ⟨1,1,by decide,by decide,by decide⟩
  refine ⟨Finset.card_pos.mpr ⟨1,H⟩,?_⟩
  have sub : (Finset.range (D+1)).filter (fun d => Powerful d ∧ d ∣ n) ⊆
      (Finset.range (D+1)).erase 0 := by
    intro x hx
    obtain ⟨hx, hp, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨Nat.ne_of_gt (powerful_pos hp), hx⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range] at hc
  omega

theorem fibre_offset_positive (F : ℕ → ℕ) (D z N : ℕ) (hD : D < z) (hz : z ≤ N)
    (hF : ∀ i, 0 < F i ∧ F i ≤ D) :
    (fibre (Finset.range N) (fun x => x+1+F (x+1)) z).card = offsetCount F D z := by
  apply Finset.card_bij (fun x _ => F (x+1)-1)
  · intro x hx
    obtain ⟨_,he⟩ := Finset.mem_filter.mp hx
    change x+1+F (x+1)=z at he
    rcases hF (x+1) with ⟨hh,ht⟩
    have e₁ : F (x+1)-1+1 = F (x+1) := by omega
    have e₂ : z-F (x+1) = x+1 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    rw [e₁,e₂]
  · intro x hx y hy e
    have ex := (Finset.mem_filter.mp hx).2
    have ey := (Finset.mem_filter.mp hy).2
    change x+1+F (x+1)=z at ex
    change y+1+F (y+1)=z at ey
    change F (x+1)-1 = F (y+1)-1 at e
    have hp := (hF (x+1)).1
    have hq := (hF (y+1)).1
    omega
  · intro j hj
    obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    let x := z-(j+1)-1
    have hx : x+1 = z-(j+1) := by dsimp [x];omega
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
    · change x+1+F (x+1)=z
      rw [hx,h]
      omega
    · rw [hx,h]
      omega

theorem periodic_iterate {F : ℕ → ℕ} {T : ℕ} (h : ∀ n,F (n+T)=F n) (n q : ℕ) :
    F (n+q*T)=F n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,h,ih]

theorem offset_iterate {F : ℕ → ℕ} {D T : ℕ} (h : ∀ n,F (n+T)=F n)
    {z : ℕ} (hz : D≤z) (q : ℕ) :
    offsetCount F D (z+q*T)=offsetCount F D z := by
  unfold offsetCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hD := Finset.mem_range.mp hj
  have H : z+q*T-(j+1)=z-(j+1)+q*T := by omega
  rw [H,periodic_iterate h]

noncomputable def profileLevel (D k y : ℕ) : ℕ :=
  if offsetCount (divisorProfile D) D (y+1+D*D.factorial) = k then 1 else 0

theorem profileLevel_periodic (D k y : ℕ) :
    profileLevel D k (y+D.factorial)=profileLevel D k y := by
  unfold profileLevel
  have h : D ≤ y+1+D*D.factorial := by
    have hpos := Nat.factorial_pos D
    have hm := Nat.mul_le_mul_left D hpos
    omega
  rw [show y+D.factorial+1+D*D.factorial = (y+1+D*D.factorial)+1*D.factorial by omega]
  rw [offset_iterate (divisorProfile_periodic D) h 1]

theorem profileLevel_le_one (D k y : ℕ) : profileLevel D k y ≤ 1 := by
  unfold profileLevel
  split <;> omega

theorem level_gap (D k N : ℕ) (hD : 0 < D) :
    let A := levelCount (shiftCut D) k N
    let B := ∑ x ∈ Finset.range N, profileLevel D k x
    A ≤ B + D ∧ B ≤ A + D := by
  let S := Finset.range N
  let A := S.filter (fun y => (fibre S (shiftCut D) (y+1)).card = k)
  let B := S.filter (fun y => offsetCount (divisorProfile D) D (y+1+D*D.factorial)=k)
  let C := Finset.range D
  have he (y : ℕ) (hy : y ∈ S) (hy' : y ∉ C) :
      ((fibre S (shiftCut D) (y+1)).card = k) ↔
      offsetCount (divisorProfile D) D (y+1+D*D.factorial)=k := by
    have hh := Finset.mem_range.mp hy
    have hz : D<y+1 := by
      have q : ¬ y < D := fun h => hy' (Finset.mem_range.mpr h)
      omega
    unfold shiftCut
    dsimp [S]
    rw [offset_iterate (divisorProfile_periodic D) hz.le,
      fibre_offset_positive (divisorProfile D) D (y+1) N hz (by omega) (divisorProfile_bounds hD)]
  have hA : A ⊆ B ∪ C := by
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    by_cases hC:y∈C
    · exact Finset.mem_union_right _ hC
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,(he y hy hC).mp h⟩)
  have hB : B ⊆ A ∪ C := by
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    by_cases hC:y∈C
    · exact Finset.mem_union_right _ hC
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,(he y hy hC).mpr h⟩)
  have h₁ := (Finset.card_le_card hA).trans (Finset.card_union_le B C)
  have h₂ := (Finset.card_le_card hB).trans (Finset.card_union_le A C)
  have hC : C.card=D := Finset.card_range D
  have hQ : B.card = ∑ x ∈ S, profileLevel D k x := by
    simp [B,profileLevel,Finset.sum_boole]
  change A.card ≤ _ ∧ _ ≤ A.card + D
  rw [←hQ]
  omega

#print axioms level_gap
end ErdosMultiplicity
