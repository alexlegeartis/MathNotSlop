module
public import PolynomialModel
public import Expansion
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Equiv
namespace TDBF
noncomputable def rFin (k : ℕ) (i : Fin (2+k)) : ℂ := roots k (finSumFinEquiv.symm i)
theorem rFin_inj (k : ℕ) : Function.Injective (rFin k) := (roots_inj k).comp finSumFinEquiv.symm.injective
theorem rFin_eval (k : ℕ) (i : Fin (2+k)) : (p k).eval (rFin k i)=0 := p_root _ _
theorem rFin_norm (k : ℕ) (i : Fin (2+k)) : ‖rFin k i‖=1 := roots_unit _ _
theorem rFin_unit (k : ℕ) (i : Fin (2+k)) : conj (rFin k i)*rFin k i=1 := by
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,rFin_norm]
  norm_num
theorem rFin_nonzero (k : ℕ) (i : Fin (2+k)) : rFin k i≠0 := by
  intro h; have := rFin_norm k i; simp [h] at this

def rawTag (k : ℕ) (i : RootIdx k) : ℤ :=
  match i with
  | .inl a => if a=0 then 1 else -1
  | .inr _ => 0
def tag (k : ℕ) (i : Fin (2+k)) : ℤ := rawTag k (finSumFinEquiv.symm i)
def plusI (k : ℕ) : Fin (2+k) := finSumFinEquiv (.inl 0)
def minusI (k : ℕ) : Fin (2+k) := finSumFinEquiv (.inl 1)

theorem tag_range (k : ℕ) (i : Fin (2+k)) : tag k i=-1 ∨ tag k i=0 ∨ tag k i=1 := by
  unfold tag rawTag
  cases h : finSumFinEquiv.symm i with
  | inl a => fin_cases a <;> simp
  | inr _ => simp
theorem tag_plus_iff (k : ℕ) (i : Fin (2+k)) : tag k i=1 ↔ i=plusI k := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j => simp [tag,rawTag,plusI]
  | inr j =>
    simp [tag,rawTag,plusI]
    intro he
    have h := congrArg Fin.val he
    simp at h
theorem tag_minus_iff (k : ℕ) (i : Fin (2+k)) : tag k i= -1 ↔ i=minusI k := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j => fin_cases j <;> simp [tag,rawTag,minusI]
  | inr j =>
    simp [tag,rawTag,minusI]
    intro he
    have h := congrArg Fin.val he
    simp at h
    omega
theorem plus_minus_ne (k : ℕ) : plusI k≠minusI k := by simp [plusI,minusI]
theorem rFin_plus (k : ℕ) : rFin k (plusI k)=w := by simp [rFin,plusI,roots]
theorem rFin_minus (k : ℕ) : rFin k (minusI k)=wbar := by simp [rFin,minusI,roots]

theorem w_nonzero : w≠0 := by intro h; have := w_norm; simp [h] at this
theorem wbar_inv : wbar=w⁻¹ := by
  rw [←one_div]
  apply (eq_div_iff w_nonzero).mpr
  rw [mul_comm,w_prod]

/-- At step t divisible by k (unless k=0), all the auxiliary roots of
unity disappear from the temporal phase, leaving only w^{t}. -/
theorem power_tag (k t : ℕ) (ht : k=0 ∨ k∣t) (i : Fin (2+k)) :
    rFin k i ^ t=(w^t)^(tag k i) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  simp only [rFin,tag,Equiv.symm_apply_apply]
  cases a with
  | inl j =>
    by_cases hj : j=0
    · simp [roots,rawTag,hj]
    · simp [roots,rawTag,hj,wbar_inv,inv_pow]
  | inr j =>
    have hk : k≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
    obtain ⟨a,ha⟩ := ht.resolve_left hk
    simp [roots,rawTag,ha,pow_mul,ζ_pow_root hk]

theorem ratio_nonone (k : ℕ) {i j : Fin (2+k)} (hne : i≠j) :
    conj (rFin k i)*rFin k j≠1 := by
  intro h
  have hh : conj (rFin k i)*rFin k j=conj (rFin k i)*rFin k i := h.trans (rFin_unit k i).symm
  have hn : conj (rFin k i)≠0 := by intro h0; have := rFin_unit k i; simp [h0] at this
  exact hne ((rFin_inj k (mul_left_cancel₀ hn hh)).symm)

theorem ratio_pow_tag (k t : ℕ) (ht : k=0 ∨ k∣t) (i j : Fin (2+k)) :
    (conj (rFin k i)*rFin k j)^t=(w^t)^(tag k j-tag k i) := by
  have hi : conj (rFin k i)=(rFin k i)⁻¹ := by
    rw [←one_div]
    exact (eq_div_iff (rFin_nonzero _ _)).mpr (rFin_unit _ _)
  rw [hi,mul_pow,inv_pow,power_tag k t ht,power_tag k t ht,zpow_sub₀ (pow_ne_zero _ w_nonzero)]
  rw [div_eq_mul_inv,mul_comm]

theorem tag_difference_two (k : ℕ) (i j : Fin (2+k)) :
    tag k j-tag k i=2 ↔ i=minusI k ∧ j=plusI k := by
  constructor
  · intro h
    have hg := tag_range k i
    have hh := tag_range k j
    rcases hg with h1|h1|h1 <;> rcases hh with h2|h2|h2 <;> try omega
    exact ⟨(tag_minus_iff k i).mp h1,(tag_plus_iff k j).mp h2⟩
  · rintro ⟨rfl,rfl⟩
    rw [(tag_minus_iff k _).mpr rfl,(tag_plus_iff k _).mpr rfl]
    norm_num

theorem tag_difference_neg_two (k : ℕ) (i j : Fin (2+k)) :
    tag k j-tag k i= -2 ↔ j=minusI k ∧ i=plusI k := by
  rw [←tag_difference_two]
  omega

theorem chosen_pair_ratio (k : ℕ) :
    conj (rFin k (minusI k))*rFin k (plusI k)=w^2 := by
  rw [rFin_minus,rFin_plus,wbar_conj]
  change star (star w)*w=w^2
  rw [star_star,pow_two]

#print axioms TDBF.ratio_pow_tag
#print axioms TDBF.tag_difference_two
end TDBF
