import Induction
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

-- All equality conditions of the deletion estimate, in any affine span.
theorem facet_equality_data {s : Finset E} {x : E} (hx : x∈hull s) (hcard : 2≤s.card)
    {R : ℝ} (hR : ∀ i∈s,sq i≤R) (hr : 0 < R-sq x)
    (hLower : ∀ i∈s,∀ y∈hull (s.erase i),(R-sq x)/((s.card:ℝ)-1)^2≤sq (x-y)) :
    ∃ w, Bary s w x ∧ (∀ i∈s,w i=1/(s.card:ℝ)) ∧ (∀ i∈s,sq i=R) ∧
      (∀ i∈s,sq (i-x)=R-sq x) ∧ ∀ i∈s,Nearest (s.erase i) x (renorm x i (w i)) := by
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hx
  let N := (s.card:ℝ)-1
  let L := (R-sq x)/N^2
  have hN : 0 < N := sub_pos.mpr (by exact_mod_cast (show 1<s.card by omega))
  have hL : 0 < L := div_pos hr (sq_pos_of_pos hN)
  have hLN : L*N^2=R-sq x := div_mul_cancel₀ _ (pow_ne_zero _ hN.ne')
  have hp : ∀ i∈s,0 < w i := by
    intro i hi
    by_contra! h
    have hz : w i=0 := le_antisymm h (hw.1 i hi)
    have H := hLower i hi x (erase_bary hw hi hz)
    rw [sub_self] at H
    change L≤‖(0:E)‖^2 at H
    simp at H; linarith
  have ht : ∀ i∈s,w i < 1 := fun i hi=>bary_weight_lt_one hw hi hcard hp
  let D : E→ℝ := fun i=>sq (x-renorm x i (w i))
  let W := ∑ i∈s,coeff (w i)
  let V := ∑ i∈s,w i*sq (i-x)
  have hD : ∀ i∈s,L≤D i := fun i hi=>hLower i hi _ (bary_renorm hw hi (ht i hi))
  have hV : V=∑ i∈s,coeff (w i)*D i := by
    apply sum_congr rfl; intro i hi; exact (renorm_cost (hp i hi) (ht i hi)).symm
  have hVW : L*W≤V := by
    rw [hV,show L*W=∑ i∈s,L*coeff (w i) by simp [W,mul_sum]]
    apply sum_le_sum; intro i hi; rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hD i hi) (coeff_pos (hp i hi) (ht i hi)).le
  have hVup : V≤R-sq x := variance_bound hw hR
  have hW : N^2≤W := coeff_sum_lower hp hw.2.1
  have hWeq : W=N^2 := le_antisymm ((mul_le_mul_iff_right₀ hL).mp (by linarith [hVW,hVup,hLN] : L*W≤L*N^2)) hW
  have hVeq : V=R-sq x := by rw [hWeq,hLN] at hVW; exact le_antisymm hVup hVW
  have Hg : ∑ i∈s,gap (s.card:ℝ) (w i)=0 := by
    have H := coeff_gap_sum hp hw.2.1
    change W=N^2+_ at H; linarith
  have hm : 0<(s.card:ℝ) := by exact_mod_cast (show 0<s.card by omega)
  have hweq : ∀ i∈s,w i=1/(s.card:ℝ) := by
    intro i hi
    have H := (sum_eq_zero_iff_of_nonneg (fun i hi=>div_nonneg (sq_nonneg _) (hp i hi).le)).mp Hg i hi
    unfold gap at H
    have H' : ((s.card:ℝ)*w i-1)^2=0 := (div_eq_zero_iff.mp H).resolve_right (hp i hi).ne'
    have H'' : (s.card:ℝ)*w i-1=0 := by simpa using H'
    apply (eq_div_iff hm.ne').2; linarith
  have hVsum := variance hw.2.1 hw.2.2
  change V= _ at hVsum
  have hRsum : ∑ i∈s,w i*(R-sq i)=0 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,hw.2.1,one_mul]; linarith
  have hSphere : ∀ i∈s,sq i=R := by
    intro i hi
    have H := (sum_eq_zero_iff_of_nonneg (fun i hi=>mul_nonneg (hp i hi).le (sub_nonneg.mpr (hR i hi)))).mp hRsum i hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (hp i hi).ne')).symm
  have HDsum : ∑ i∈s,coeff (w i)*(D i-L)=0 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,←hV,←sum_mul]
    change V-W*L=0
    rw [hWeq,hVeq]; linarith
  have hDEq : ∀ i∈s,D i=L := by
    intro i hi
    have H := (sum_eq_zero_iff_of_nonneg (fun i hi=>mul_nonneg (coeff_pos (hp i hi) (ht i hi)).le (sub_nonneg.mpr (hD i hi)))).mp HDsum i hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (coeff_pos (hp i hi) (ht i hi)).ne')
  have hRad : ∀ i∈s,sq (i-x)=R-sq x := by
    intro i hi
    have H := renorm_cost (x:=x) (i:=i) (hp i hi) (ht i hi)
    change coeff (w i)*D i=w i*sq (i-x) at H
    rw [hDEq i hi,hweq i hi] at H
    have Hcoef : coeff (1/(s.card:ℝ))=N^2/(s.card:ℝ) := by
      unfold coeff; dsimp [N]; field_simp [hm.ne']
    rw [Hcoef] at H
    field_simp [hm.ne'] at H
    linarith [hLN]
  refine ⟨w,hw,hweq,hSphere,hRad,fun i hi=>⟨bary_renorm hw hi (ht i hi),?_⟩⟩
  intro y hy
  change D i≤sq (x-y)
  rw [hDEq i hi]; exact hLower i hi y hy

end BF
