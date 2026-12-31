import Core
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

def coeff (t : ℝ) : ℝ := (1-t)^2/t
def gap (m t : ℝ) : ℝ := (m*t-1)^2/t
def renorm (x i : E) (t : ℝ) : E := (1/(1-t)) • (x-t•i)

theorem coeff_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 0<coeff t := div_pos (sq_pos_of_pos (sub_pos.mpr ht')) ht

theorem coeff_gap_sum {s : Finset E} {w : E→ℝ} (hp : ∀ i∈s,0<w i) (hs : ∑ i∈s,w i=1) :
    ∑ i∈s,coeff (w i)=((s.card:ℝ)-1)^2+∑ i∈s,gap (s.card:ℝ) (w i) := by
  have H : ∀ i∈s, coeff (w i)=((1-(s.card:ℝ)^2)*w i+2*(s.card:ℝ)-2)+gap (s.card:ℝ) (w i) := by
    intro i hi; unfold coeff gap; field_simp [(hp i hi).ne']; ring
  rw [sum_congr rfl H,sum_add_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,hs,mul_one,sum_const,sum_const]
  simp only [nsmul_eq_mul]
  ring

theorem coeff_sum_lower {s : Finset E} {w : E→ℝ} (hp : ∀ i∈s,0<w i) (hs : ∑ i∈s,w i=1) :
    ((s.card:ℝ)-1)^2≤∑ i∈s,coeff (w i) := by
  rw [coeff_gap_sum hp hs]
  exact le_add_of_nonneg_right (sum_nonneg (fun i hi=>div_nonneg (sq_nonneg _) (hp i hi).le))

theorem renorm_cost {x i : E} {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    coeff t*sq (x-renorm x i t)=t*sq (i-x) := by
  rw [sq_sub_comm x,renorm,renorm_diff ht',sq_smul,sq_sub_comm x i]
  unfold coeff
  field_simp [ht.ne',show 1-t≠0 by linarith]
  <;> ring

theorem facet_exists {s : Finset E} {x : E} (hx : x∈hull s) (hcard : 2≤s.card)
    {R : ℝ} (hR : ∀ i∈s,sq i≤R) :
    ∃ i∈s,∃ y∈hull (s.erase i),sq (x-y)≤(R-sq x)/((s.card:ℝ)-1)^2 := by
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hx
  have hres := residual_nonneg hx hR
  by_cases H : ∃ i∈s,w i=0
  · obtain ⟨i,hi,hz⟩:=H
    exact ⟨i,hi,x,erase_bary hw hi hz,by rw [sub_self]; change ‖(0:E)‖^2 ≤ _; simpa using div_nonneg hres (sq_nonneg ((s.card:ℝ)-1))⟩
  have hp : ∀ i∈s,0<w i := fun i hi=>lt_of_le_of_ne (hw.1 i hi) (fun h=>H ⟨i,hi,h.symm⟩)
  have ht : ∀ i∈s,w i<1 := fun i hi=>bary_weight_lt_one hw hi hcard hp
  have hn : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmin⟩:=s.exists_min_image (fun i=>sq (x-renorm x i (w i))) hn
  let δ := sq (x-renorm x i (w i))
  have hd : 0≤δ := sq_nonneg' _
  have H1 : δ*(∑ j∈s, coeff (w j))≤∑ j∈s,w j*sq (j-x) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [←renorm_cost (hp j hj) (ht j hj)]
    rw [mul_comm (coeff (w j))]
    exact mul_le_mul_of_nonneg_right (hmin j hj) (coeff_pos (hp j hj) (ht j hj)).le
  have H2 := variance_bound hw hR
  have H3 := mul_le_mul_of_nonneg_left (coeff_sum_lower hp hw.2.1) hd
  have hn' : 0<(s.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<s.card by omega))
  refine ⟨i,hi,renorm x i (w i),bary_renorm hw hi (ht i hi),?_⟩
  exact (le_div_iff₀ (sq_pos_of_pos hn')).2 (le_trans H3 (le_trans H1 H2))

theorem vertex_exists {s : Finset E} {x : E} (hx : x∈hull s) {R : ℝ} (hR : ∀ i∈s,sq i≤R) :
    ∃ i∈s,sq (x-i)≤R-sq x := by
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hx
  have hn := hull_nonempty_finset hx
  obtain ⟨i,hi,hmin⟩:=s.exists_min_image (fun i=>sq (x-i)) hn
  have H : (∑j∈s,w j)*sq (x-i)≤∑j∈s,w j*sq (j-x) := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj; rw [sq_sub_comm j x]; exact mul_le_mul_of_nonneg_left (hmin j hj) (hw.1 j hj)
  rw [hw.2.1,one_mul] at H
  exact ⟨i,hi,le_trans H (variance_bound hw hR)⟩

end BF
