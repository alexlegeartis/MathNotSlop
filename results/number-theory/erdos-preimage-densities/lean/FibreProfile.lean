import PeriodicDensity
import PeriodicTransfer

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity

def offsetCount (F : ℕ → ℕ) (D y : ℕ) : ℕ :=
  (Finset.range D |>.filter fun j => F (y-(j+1)) = j+1).card

theorem periodic_offset_profile (F : ℕ → ℕ) (D T : ℕ)
    (hper : ∀ i, F (i+T) = F i) :
    ∀ x, offsetCount F D (D+(x+T)) = offsetCount F D (D+x) := by
  intro x
  unfold offsetCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hb : j < D := Finset.mem_range.mp hj
  have h : D+(x+T)-(j+1) = D+x-(j+1)+T := by omega
  rw [h,hper]

theorem finite_fibre_offset_count (F : ℕ → ℕ) (D y N : ℕ) (hD : D ≤ y) (hy : y ≤ N)
    (hF : ∀ i, 0 < F i ∧ F i ≤ D) :
    (fibre (Finset.range N) (fun x => x+F x) y).card = offsetCount F D y := by
  apply Finset.card_bij (fun x _ => F x-1)
  · intro x hx
    obtain ⟨_,he⟩ := Finset.mem_filter.mp hx
    rcases hF x with ⟨hh,ht⟩
    have e₁ : F x-1+1 = F x := by omega
    have e₂ : y-F x = x := by change x+F x=y at he; omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    rw [e₁,e₂]
  · intro x hx z hz e
    have ex := (Finset.mem_filter.mp hx).2
    have ez := (Finset.mem_filter.mp hz).2
    change x+F x=y at ex
    change z+F z=y at ez
    change F x-1 = F z-1 at e
    have hp := (hF x).1
    have hq := (hF z).1
    omega
  · intro j hj
    obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨y-(j+1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · change y-(j+1)+F (y-(j+1))=y
      omega
    · omega

theorem density_of_offset_level (F : ℕ → ℕ) (D T k : ℕ) (hT : 0 < T)
    (hper : ∀ i, F (i+T) = F i) :
    let v := fun x => if offsetCount F D (D+x) = k then (1:ℕ) else 0
    Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range n, v i : ℕ) : ℝ) / n) atTop
      (𝓝 (((∑ i ∈ Finset.range T, v i : ℕ) : ℝ) / T)) := by
  intro v
  apply periodic_density v hT
  · intro i
    dsimp [v]
    rw [periodic_offset_profile F D T hper i]
  · intro i
    dsimp [v]
    split <;> omega
#print axioms finite_fibre_offset_count
#print axioms density_of_offset_level
end ErdosMultiplicity
