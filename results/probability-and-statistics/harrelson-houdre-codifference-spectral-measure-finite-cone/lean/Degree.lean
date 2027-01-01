import Companion
open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory Set
namespace Codiff
noncomputable section

/-- Continuity of any literal matrix Laurent representation. -/
theorem trig_cont {m : ℕ} {p : Circle→ℝ} (H : Trig m p) : Continuous p := by
  obtain ⟨A,hA⟩ := H
  have he : p=fun z : Circle => (∑ i,∑ j,A i j*(z:ℂ)^((i.val:ℤ)-j.val)).re := by
    funext z
    rw [←hA z,Complex.ofReal_re]
  rw [he]
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (cont_monomial _)

/-- Finite Fourier support of a real measure density of degree ≤m. -/
theorem trig_tail {m : ℕ} {p : Circle→ℝ} (H : Trig m p) (hn : ∀ z,0≤p z)
    (h : ℕ) (hh : m<h) :
    momentZ (spectral haarCircle p) (h:ℤ)=0 := by
  have hp := trig_cont H
  obtain ⟨A,hA⟩ := H
  rw [density_moment haarCircle p hp.measurable hn]
  let f (i j : Fin (m+1)) (z : Circle) : ℂ :=
    A i j*(z:ℂ)^((i.val:ℤ)-j.val+h)
  have he (z : Circle) : (p z:ℂ)*(z:ℂ)^(h:ℤ)=∑ i,∑ j,f i j z := by
    rw [hA,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [zpow_add₀ (Circle.coe_ne_zero z),mul_assoc]
  have hi (i j) : Integrable (f i j) haarCircle := (int_monomial haarCircle _).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_eq_zero
  intro i hi'
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_eq_zero
  intro j hj
  unfold f
  rw [integral_const_mul,←momentZ,orth,if_neg (by omega),mul_zero]

/-- Every degree-bounded Fourier series can be represented by a matrix on
the two coordinate axes. Using both signs directly avoids any choice
of an unspecified polynomial representative. -/
def rawA (m : ℕ) (μ : Measure Circle) (i j : Fin (m+1)) : ℂ :=
  if i=0 then momentZ μ (j.val:ℤ)
  else if j=0 then momentZ μ (-(i.val:ℤ)) else 0

def raw (m : ℕ) (μ : Measure Circle) (z : Circle) : ℂ :=
  ∑ i : Fin (m+1),∑ j : Fin (m+1), rawA m μ i j*(z:ℂ)^((i.val:ℤ)-j.val)

theorem raw_expanded (m : ℕ) (μ : Measure Circle) (z : Circle) :
    raw m μ z =
      (∑ j : Fin (m+1), momentZ μ (j.val:ℤ)*(z:ℂ)^(-(j.val:ℤ))) +
      ∑ i : Fin (m+1), if i=0 then 0 else momentZ μ (-(i.val:ℤ))*(z:ℂ)^(i.val:ℤ) := by
  unfold raw
  rw [←Finset.sum_erase_add _ (fun i : Fin (m+1) =>
    ∑ j : Fin (m+1),rawA m μ i j*(z:ℂ)^((i.val:ℤ)-j.val))
      (Finset.mem_univ (0:Fin (m+1))),
      ←Finset.sum_erase_add _ (fun i : Fin (m+1) =>
        if i=0 then 0 else momentZ μ (-(i.val:ℤ))*(z:ℂ)^(i.val:ℤ))
        (Finset.mem_univ (0:Fin (m+1)))]
  have he : (∑ i ∈ Finset.univ.erase (0:Fin (m+1)),
        ∑ j : Fin (m+1),rawA m μ i j*(z:ℂ)^((i.val:ℤ)-j.val)) =
      (∑ i ∈ Finset.univ.erase (0:Fin (m+1)),
        if i=0 then 0 else momentZ μ (-(i.val:ℤ))*(z:ℂ)^(i.val:ℤ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h0 : i≠0 := (Finset.mem_erase.mp hi).1
    rw [if_neg h0,Finset.sum_eq_single (0:Fin (m+1))]
    · simp [rawA,h0,Fin.val_zero]
    · intro j hj hj0
      simp [rawA,h0,hj0]
    · simp
  rw [he]
  simp [rawA,Fin.val_zero,add_comm]

theorem raw_conj (m : ℕ) (μ : Measure Circle) (z : Circle) :
    conj (raw m μ z)=raw m μ z := by
  rw [raw_expanded]
  let f (j : Fin (m+1)) := momentZ μ (j.val:ℤ)*(z:ℂ)^(-(j.val:ℤ))
  have hz (n : ℤ) : conj ((z:ℂ)^n)=(z:ℂ)^(-n) := by
    rw [←Circle.coe_zpow,←Circle.coe_inv_eq_conj,←Circle.coe_zpow,zpow_neg]
  have hcom (j : Fin (m+1)) : conj (f j)=momentZ μ (-(j.val:ℤ))*(z:ℂ)^(j.val:ℤ) := by
    unfold f
    rw [map_mul,hz,←moment_neg,neg_neg]
  change conj ((∑ j,f j)+_)=(∑ j,f j)+_
  simp_rw [←hcom]
  rw [←Finset.sum_erase_add _ f (Finset.mem_univ (0:Fin (m+1))),
      ←Finset.sum_erase_add _ (fun i : Fin (m+1) => if i=0 then 0 else conj (f i))
        (Finset.mem_univ (0:Fin (m+1)))]
  have he : (∑ x ∈ Finset.univ.erase (0:Fin (m+1)), if x=0 then 0 else conj (f x)) =
      ∑ x ∈ Finset.univ.erase (0:Fin (m+1)), conj (f x) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [(Finset.mem_erase.mp hx).1]
  rw [he]
  simp only [if_pos rfl,add_zero,map_add,map_sum,map_star, RCLike.conj_conj]
  have hzero : conj (f 0)=f 0 := by
    unfold f
    simp only [Fin.val_zero,Nat.cast_zero,neg_zero,zpow_zero,mul_one]
    rw [←moment_neg,neg_zero]
  rw [hzero]
  simp
  ring

def rawReal (m : ℕ) (μ : Measure Circle) (z : Circle) : ℝ := (raw m μ z).re

theorem rawReal_eq (m : ℕ) (μ : Measure Circle) (z : Circle) :
    (rawReal m μ z:ℂ)=raw m μ z := by
  apply Complex.ext
  · simp [rawReal]
  · have H := congrArg Complex.im (raw_conj m μ z)
    rw [Complex.conj_im] at H
    simp only [Complex.ofReal_im]
    linarith

theorem raw_trig (m : ℕ) (μ : Measure Circle) : Trig m (rawReal m μ) :=
  ⟨rawA m μ,rawReal_eq m μ⟩

end
end Codiff
