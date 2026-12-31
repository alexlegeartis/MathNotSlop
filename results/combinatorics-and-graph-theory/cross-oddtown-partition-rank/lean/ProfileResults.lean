import ThresholdClosed
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

def ValidShape (k t b ell : ℕ) : Prop :=
  1≤b ∧ b≤ell ∧ ell+b≤k ∧ ell<t ∧ (((b-1).choose (t-1-ell)) : ZMod 2) ≠ 0

theorem threshold_degree_pos (k t : ℕ) (ht : 2≤t) (htk : t≤k) :
    0 < degree (thresholdProfile k t) := by
  by_contra hn
  have he : degree (thresholdProfile k t)=0 := by omega
  obtain ⟨z,hz⟩ := (degree_zero_iff_constant _).mp he
  obtain ⟨P,hP,hb⟩ := shape_exists k 1 1 (by decide) (by decide) (by omega)
  have h1 : thresholdProfile k t P = 1 := by simp [thresholdProfile,hP,show 1<t by omega]
  have h0 : thresholdProfile k t (⊥ : Part k)=0 := by
    unfold thresholdProfile
    rw [Finpartition.card_bot,card_univ,Fintype.card_fin]
    exact if_neg (by omega)
  have hh := (hz P)
  rw [h1] at hh
  have hh' := hz (⊥ : Part k)
  rw [h0] at hh'
  exact one_ne_zero (hh.trans hh'.symm)

theorem valid_shape_le_degree {k t b ell : ℕ} (H : ValidShape k t b ell) :
    b≤degree (thresholdProfile k t) := by
  obtain ⟨hb,hbe,hk,ht,hc⟩ := H
  obtain ⟨P,hP,hbP⟩ := shape_exists k ell b hb hbe hk
  have hcf : coeff (thresholdProfile k t) P ≠ 0 := by
    rw [threshold_coefficient_closed P (hbP.symm ▸ hb),hP,hbP,if_pos ht]
    exact hc
  exact hbP ▸ bcount_le_degree _ P hcf

theorem degree_shape_max (k t : ℕ) (ht : 2≤t) (htk : t≤k) :
    (∃ ell, ValidShape k t (degree (thresholdProfile k t)) ell) ∧
      ∀ b ell, ValidShape k t b ell → b≤degree (thresholdProfile k t) := by
  obtain ⟨P,hc,hdeg,_,_⟩ := degree_best (thresholdProfile k t) (threshold_degree_pos k t ht htk)
  have hb : 1≤bcount P := by rw [hdeg]; exact threshold_degree_pos k t ht htk
  have hbound := block_bounds P
  have hcoeff := threshold_coefficient_closed (t:=t) P hb
  have hlt : P.parts.card<t := by
    by_contra he
    rw [hcoeff,if_neg he] at hc
    exact hc rfl
  have hodd : (((bcount P-1).choose (t-1-P.parts.card)) : ZMod 2) ≠ 0 := by
    rwa [hcoeff,if_pos hlt] at hc
  exact ⟨⟨P.parts.card,hdeg ▸ hb,hdeg ▸ hbound.1,hdeg ▸ hbound.2,hlt,hdeg ▸ hodd⟩,
    fun _ _ H => valid_shape_le_degree H⟩

theorem degree_threshold_full (k : ℕ) (hk : 2≤k) :
    degree (thresholdProfile k k)=k/2 := by
  have H := degree_shape_max k k hk le_rfl
  obtain ⟨ell,hV⟩ := H.1
  obtain ⟨hb,hbe,hk',hlt,hodd⟩ := hV
  apply le_antisymm (by omega)
  have hB : ValidShape k k (k/2) (k-k/2) := by
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    have he : k-1-(k-k/2)=k/2-1 := by omega
    rw [he,Nat.choose_self,Nat.cast_one]
    exact one_ne_zero
  exact valid_shape_le_degree hB

theorem degree_threshold_small (k t : ℕ) (ht : 2≤t) (hkt : 2*t-2≤k) :
    degree (thresholdProfile k t)=t-1 := by
  have H := degree_shape_max k t ht (by omega)
  obtain ⟨ell,hV⟩ := H.1
  obtain ⟨hb,hbe,hk',hlt,hodd⟩ := hV
  apply le_antisymm (by omega)
  have hB : ValidShape k t (t-1) (t-1) := by
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    rw [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one]
    exact one_ne_zero
  exact valid_shape_le_degree hB

theorem degree_6_5 : degree (thresholdProfile 6 5)=2 := by
  have H := degree_shape_max 6 5 (by decide) (by decide)
  obtain ⟨ell,hV⟩ := H.1
  obtain ⟨hb,hbe,hk',hlt,hodd⟩ := hV
  have hle : degree (thresholdProfile 6 5)≤2 := by
    by_contra hn
    have hd : degree (thresholdProfile 6 5)=3 := by omega
    have he : ell=3 := by omega
    rw [hd,he] at hodd
    exact hodd (by decide)
  apply le_antisymm hle
  exact valid_shape_le_degree (k:=6) (t:=5) (b:=2) (ell:=4) (by unfold ValidShape; decide)

theorem div_floor_bound (m k : ℕ) (hk : 0<k) (hm : 2*k≤m) :
    m≤3*k*(m/k-1) := by
  have hq : 2≤m/k := (Nat.le_div_iff_mul_le hk).mpr hm
  have h1 : m≤k*(m/k+1) := by
    have hmod := Nat.mod_lt m hk
    have hdiv := Nat.mod_add_div m k
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 := Nat.mul_le_mul_left k (show m/k+1 ≤ 3*(m/k-1) by omega)
  exact h1.trans (by simpa [Nat.mul_left_comm,Nat.mul_assoc] using h2)

theorem nonconstant_profile_exact_bounds {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p)
    (hk : 2≤k) (hd : 0<degree f) (m : ℕ) (hm : 2*k≤m) :
    m^(degree f) ≤ (3*k)^(degree f) * minGround f hk m ∧
    minGround f hk m ≤ (Fintype.card (Part k)*p+k) * m^(degree f) := by
  have hl := finite_profile_lower f hk hd (minGround_realizes f hk m)
  have hu := finite_profile_upper f hk m (by omega)
  constructor
  · have hh := Nat.pow_le_pow_left (div_floor_bound m k (by omega) hm) (degree f)
    rw [Nat.mul_pow] at hh
    exact hh.trans (Nat.mul_le_mul_left _ hl)
  · have hc : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2)))
    have hd' : m≤m^(degree f) := by
      conv_lhs => rw [← Nat.pow_one m]
      exact Nat.pow_le_pow_right (by omega) hd
    exact hu.trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc.trans hd')) _)

theorem constant_profile_exact_bounds {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p)
    (hk : 2≤k) (hd : degree f=0) (m : ℕ) (hm : 0<m) :
    Nat.clog 2 m ≤ minGround f hk m ∧
      minGround f hk m ≤ Fintype.card (Part k)*p+k*Nat.clog 2 m := by
  exact ⟨binaryLabel_lower f hk (minGround_realizes f hk m),by simpa [hd] using finite_profile_upper f hk m hm⟩

theorem threshold_original_condition {k t m n : ℕ}
    (A : Fin k → Fin m → Finset (Fin n)) :
    (∀ i, (intersectionSize A i : ZMod 2)=thresholdProfile k t (equalityPart i)) ↔
      ∀ i, 2 ∣ intersectionSize A i ↔ t≤(Finset.univ.image i).card := by
  constructor
  · intro H i
    rw [← ZMod.natCast_eq_zero_iff, H, thresholdProfile, labelsCard]
    split_ifs <;> simp_all
  · intro H i
    have hh := H i
    rw [← ZMod.natCast_eq_zero_iff] at hh
    rw [thresholdProfile, labelsCard]
    split_ifs with h
    · have hne : (intersectionSize A i : ZMod 2) ≠ 0 := fun h0 => by have := hh.mp h0; omega
      exact (show ∀ x : ZMod 2, x≠0→x=1 from by decide) _ hne
    · exact hh.mpr (by omega)

theorem no_bound_of_degree_lt {k t : ℕ} (hk : 2≤k)
    (hdpos : 0<degree (thresholdProfile k t))
    (hdlt : degree (thresholdProfile k t)<k/2) :
    ¬ ∃ C : ℕ, ∀ m n : ℕ, ∀ A : Fin k → Fin m → Finset (Fin n),
      (∀ a, Function.Injective (A a)) →
      (∀ i, 2 ∣ intersectionSize A i ↔ t≤(Finset.univ.image i).card) → m^(k/2)≤C*n := by
  classical
  rintro ⟨C,H⟩
  let D := Fintype.card (Part k)*2+k
  let m := C*D+2*k+1
  let f := thresholdProfile k t
  let d := degree f
  let n := minGround f hk m
  have hh := (nonconstant_profile_exact_bounds f hk hdpos m (by dsimp only [m]; omega)).2
  have hn : n ≤ D*m^d := hh
  obtain ⟨A,hA,hP⟩ := minGround_realizes f hk m
  have hC := H m n A hA ((threshold_original_condition A).mp hP)
  have hpow : m^(d+1)≤m^(k/2) := Nat.pow_le_pow_right (by dsimp only [m]; omega) (by exact hdlt)
  have hh' : m^(d+1)≤C*D*m^d := hpow.trans (hC.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn))
  have hpos : 0<m^d := pow_pos (by dsimp only [m]; omega) _
  have hmul : m*m^d≤(C*D)*m^d := by rw [Nat.mul_comm m, ← pow_succ]; exact hh'
  have hc := Nat.le_of_mul_le_mul_right hmul hpos
  dsimp only [m] at hc
  omega

theorem conjecture1_false :
    ¬ ∃ C : ℕ, ∀ m n : ℕ, ∀ A : Fin 6 → Fin m → Finset (Fin n),
      (∀ a, Function.Injective (A a)) →
      (∀ i, 2 ∣ intersectionSize A i ↔ 5≤(Finset.univ.image i).card) → m^3≤C*n :=
  no_bound_of_degree_lt (k:=6) (t:=5) (by decide)
    (by rw [degree_6_5]; decide) (by rw [degree_6_5]; decide)

end CrossOddtown

