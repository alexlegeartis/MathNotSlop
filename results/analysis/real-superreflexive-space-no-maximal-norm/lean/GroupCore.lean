import TwoRoots

noncomputable section
namespace MaximalNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual group of linear isometries of an equivalent norm, as the
subgroup of units in the bounded operator ring. -/
def IsoSubgroup (p : EqNorm E) : Subgroup (Op E)ˣ where
  carrier := {u | ∀ x, p.val ((u : Op E) x) = p.val x}
  one_mem' := by intro x; rfl
  mul_mem' := by intro a b ha hb x; change p.val (a.val (b.val x)) = p.val x; rw [ha,hb]
  inv_mem' := by
    intro a ha x
    have hh := ha (a.inv x)
    have h : a.val (a.inv x) = x := congrArg (fun f : Op E => f x) a.val_inv
    rw [h] at hh
    exact hh.symm

def isoVal (p : EqNorm E) : IsoSubgroup p →* Op E :=
  (Units.coeHom (Op E)).comp (IsoSubgroup p).subtype

lemma isoVal_injective (p : EqNorm E) : Function.Injective (isoVal p) := by
  intro u v h
  exact Subtype.ext (Units.ext h)

lemma isoVal_preserves (p : EqNorm E) (u : IsoSubgroup p) (x:E) :
    p.val (isoVal p u x) = p.val x := u.property x

lemma unit_bijective (u : (Op E)ˣ) : Function.Bijective (u : Op E) := by
  have hleft : Function.LeftInverse u.inv u.val := fun x =>
    congrArg (fun f : Op E => f x) u.inv_val
  have hright : Function.RightInverse u.inv u.val := fun x =>
    congrArg (fun f : Op E => f x) u.val_inv
  exact ⟨hleft.injective,hright.surjective⟩

lemma isoVal_mem (p : EqNorm E) (u : IsoSubgroup p) : isoVal p u ∈ Isometries p :=
  ⟨unit_bijective u.val,u.property⟩

lemma isometries_eq_range (p : EqNorm E) : Isometries p = Set.range (isoVal p) := by
  ext g; constructor
  · intro hg
    let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective g.toLinearMap hg.1
    obtain ⟨c,hc,hl⟩ := p.lower
    obtain ⟨C,hC,hu⟩ := p.upper
    have hb (x : E) : ‖e.symm x‖ ≤ (C/c) * ‖x‖ := by
      have hh : p.val (e.symm x) = p.val x := by
        have h := hg.2 (e.symm x)
        change p.val (e (e.symm x)) = p.val (e.symm x) at h
        rw [e.apply_symm_apply] at h
        exact h.symm
      have hh' := (hl (e.symm x)).trans (hh ▸ hu x)
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hh')
    let inv : Op E := e.symm.toLinearMap.mkContinuous (C/c) hb
    have hi : g * inv = 1 := by ext x; exact e.apply_symm_apply x
    have hj : inv * g = 1 := by ext x; exact e.symm_apply_apply x
    let u : (Op E)ˣ := ⟨g,inv,hi,hj⟩
    exact ⟨⟨u,hg.2⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact isoVal_mem p u

lemma isoVal_continuous (p : EqNorm E) : Continuous (isoVal p) :=
  Units.continuous_val.comp continuous_subtype_val

lemma isoVal_bound (p : EqNorm E) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ x, c*‖x‖ ≤ p.val x) (hu : ∀ x,p.val x ≤ C*‖x‖)
    (u : IsoSubgroup p) : ‖isoVal p u‖ ≤ C/c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC.le hc.le)
  intro x
  have hh := (hl (isoVal p u x)).trans ((isoVal_preserves p u x).symm ▸ hu x)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hh)

lemma reference_iso_bound (u : IsoSubgroup (referenceNorm : EqNorm E)) :
    ‖isoVal referenceNorm u‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact le_of_eq (isoVal_preserves referenceNorm u x)

open scoped Quaternion

def unitQuaternion : Subgroup ℍˣ where
  carrier := {u | ‖(u:ℍ)‖=1}
  one_mem' := norm_one
  mul_mem' := by intro a b ha hb; change ‖(a:ℍ)*(b:ℍ)‖=1; rw [norm_mul,ha,hb,mul_one]
  inv_mem' := by intro a ha; change ‖(↑(a⁻¹):ℍ)‖=1; rw [Units.val_inv_eq_inv_val,norm_inv,ha,inv_one]

abbrev UQuat := unitQuaternion

def quatVal : UQuat →* ℍ := (Units.coeHom ℍ).comp unitQuaternion.subtype

lemma quatVal_injective : Function.Injective quatVal :=
  fun _ _ h => Subtype.ext (Units.ext h)

lemma quatVal_continuous : Continuous quatVal := Units.continuous_val.comp continuous_subtype_val

lemma quatVal_norm (u : UQuat) : ‖quatVal u‖=1 := u.property

lemma norm_unit_of_bounded_powers (q : ℍˣ) (K:ℝ)
    (hb : ∀ n : ℤ, ‖((q^n:ℍˣ):ℍ)‖ ≤ K) : ‖(q:ℍ)‖=1 := by
  have hn : ∀ n : ℕ, ‖(q:ℍ)‖^n ≤ K := by
    intro n; simpa [norm_pow] using hb (n:ℤ)
  have hi : ∀ n : ℕ, ‖((q⁻¹:ℍˣ):ℍ)‖^n ≤ K := by
    intro n; simpa [zpow_neg,norm_pow] using hb (-(n:ℤ))
  have hle : ‖(q:ℍ)‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n,hn'⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt h)) (K+1))
    linarith [hn n,hn' n le_rfl]
  have hinv : ‖((q⁻¹:ℍˣ):ℍ)‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n,hn'⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt h)) (K+1))
    linarith [hi n,hn' n le_rfl]
  rw [Units.val_inv_eq_inv_val,norm_inv] at hinv
  have hpos : 0 < ‖(q:ℍ)‖ := norm_pos_iff.mpr (Units.ne_zero q)
  have hge : 1 ≤ ‖(q:ℍ)‖ := (inv_le_one₀ hpos).mp hinv
  exact le_antisymm hle hge

end MaximalNorm

