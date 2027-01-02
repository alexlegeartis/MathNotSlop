import Lattice
noncomputable section
open Finset Set Function
open scoped Classical BigOperators
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]
theorem sqrt_gt_one {c : ℝ} (hc : 1<c) : 1<Real.sqrt c := by
  rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hc

theorem normal_term {c : ℝ} (hc : 0<c) (a : α) :
    (Real.sqrt c)^(delta a)=c^(up a)/c^((countI α:ℝ)/2) := by
  rw [←Real.rpow_intCast,Real.sqrt_eq_rpow,←Real.rpow_mul hc.le]
  have he : (1/(2:ℝ))*(delta a:ℝ)=(up a:ℝ)-(countI α:ℝ)/2 := by
    unfold delta; push_cast; ring
  rw [he,Real.rpow_sub hc,Real.rpow_natCast]

variable (L : Type*) [DistribLattice L] [Fintype L]
def latRaw (c : ℝ) : ℝ := ∑ a : JI L,c^(univ.filter (fun x : L=>a.val≤x)).card
def latGood (c : ℝ) : Prop := (Fintype.card (JI L):ℝ)*c^((Fintype.card L:ℝ)/2)≤latRaw L c

theorem lat_normal [OrderBot L] {c : ℝ} (hc : 0<c) :
    score (Real.sqrt c) (JI L)=latRaw L c / c^((Fintype.card L:ℝ)/2) := by
  unfold score latRaw
  simp_rw [normal_term hc,←lat_count (L:=L),←lat_up (L:=L)]
  rw [Finset.sum_div]

theorem lat_good_iff [OrderBot L] {c : ℝ} (hc : 0<c) :
    latGood L c ↔ (Fintype.card (JI L):ℝ)≤score (Real.sqrt c) (JI L) := by
  unfold latGood; rw [lat_normal L hc]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hc _)).symm

theorem lat_eq_iff [OrderBot L] {c : ℝ} (hc : 0<c) :
    latRaw L c=(Fintype.card (JI L):ℝ)*c^((Fintype.card L:ℝ)/2) ↔
    score (Real.sqrt c) (JI L)=Fintype.card (JI L) := by
  rw [lat_normal L hc]
  have H := Real.rpow_pos_of_pos hc ((Fintype.card L:ℝ)/2)
  exact (div_eq_iff H.ne').symm
end DS
