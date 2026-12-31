import ExactPools
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

theorem singleton_block_count {k : ℕ} (P : Part k) :
    (P.parts.filter (fun B => B.card=1)).card = P.parts.card-bcount P := by
  classical
  have he : P.parts.filter (fun B => B.card=1) = P.parts.filter (fun B => ¬2≤B.card) := by
    ext B
    simp only [mem_filter]
    constructor
    · rintro ⟨hB,h⟩; exact ⟨hB,by omega⟩
    · rintro ⟨hB,h⟩
      have hp := card_pos.mpr (P.nonempty_of_mem_parts hB)
      exact ⟨hB,by omega⟩
  have hh := Finset.card_filter_add_card_filter_not (s:=P.parts) (fun B => 2≤B.card)
  rw [he,bcount,nonBlocks]
  omega

section Mobius

variable {α F : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [Field F]

def pointDelta (a b : α) : F := if b=a then 1 else 0
noncomputable def mobius (a b : α) : F := zetaCoeff (pointDelta a) b

theorem mobius_sum (a b : α) :
    (∑ z∈lowerSet b, (mobius a z : F)) = pointDelta a b := (zeta_sum _ _).symm

theorem mobius_off_order (a b : α) (h : ¬a≤b) : (mobius a b : F)=0 := by
  classical
  revert h
  refine (Finite.wellFounded_of_trans_of_irrefl (r := (· < ·))).induction
    (C := fun b => ¬a≤b → (mobius a b : F)=0) b ?_
  intro b ih hab
  unfold mobius
  have hne : b≠a := fun h => hab (by rw [h])
  rw [zetaCoeff_eq,pointDelta,if_neg hne]
  have hz : (∑ z∈strictSet b, zetaCoeff (pointDelta a) z : F)=0 := by
    apply Finset.sum_eq_zero
    intro z hz
    exact ih z ((mem_strictSet _ _).mp hz) (fun he => hab (he.trans ((mem_strictSet _ _).mp hz).le))
  rw [hz,sub_zero]

theorem mobius_formula (f : α→F) (b : α) :
    zetaCoeff f b = ∑ a∈lowerSet b, (mobius a b : F)*f a := by
  classical
  let c : α→F := fun b => ∑ a : α, mobius a b * f a
  have hc : ∀ b, f b = ∑ z∈lowerSet b, c z := by
    intro b
    change f b = ∑ z∈lowerSet b, ∑ a : α, mobius a z * f a
    rw [Finset.sum_comm]
    have hh (a : α) : (∑ z∈lowerSet b, (mobius a z : F)*f a) = if b=a then f b else 0 := by
      rw [← Finset.sum_mul,mobius_sum,pointDelta]
      split_ifs with h
      · simp [h]
      · simp
    simp only [hh]
    simp
  have he := zeta_unique f c hc
  rw [← he]
  change (∑ a : α, mobius a b * f a) = _
  rw [lowerSet,Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : a≤b
    · simp [h]
    · simp [h,mobius_off_order a b h]

end Mobius

theorem partition_mobius_formula {k : ℕ} {F : Type*} [Field F] (f : Part k→F) (P : Part k) :
    coeff f P = ∑ Q∈lowerSet P, mobius Q P * f Q := mobius_formula f P

theorem realizes_mono_ground {k p : ℕ} (f : Part k → ZMod p) (hk : 2≤k)
    {m n n' : ℕ} (hle : n≤n') (H : Realizes f m n) : Realizes f m n' := by
  classical
  obtain ⟨A,hA,hP⟩ := H
  let E := Fin.castLEEmb hle
  let A' : Fin k → Fin m → Finset (Fin n') := fun j i => (A j i).map E
  refine ⟨A',fun a i j he => hA a (Finset.map_injective E he),?_⟩
  intro i
  have he : intersectionSize A' i = intersectionSize A i := by
    unfold intersectionSize
    have hh : (univ.filter (fun z : Fin n' => ∀ a,z∈A' a (i a))) =
        (univ.filter (fun z : Fin n => ∀ a,z∈A a (i a))).map E := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_map,A']
      constructor
      · intro H'
        obtain ⟨x,hx,hxz⟩ := H' ⟨0,by omega⟩
        refine ⟨x,?_ ,hxz⟩
        intro a
        obtain ⟨y,hy,hyz⟩ := H' a
        have hxy := E.injective (hxz.trans hyz.symm)
        rwa [hxy]
      · rintro ⟨x,hx,hxz⟩ a
        exact ⟨x,hx a,hxz⟩
    rw [hh,card_map]
  rw [he]
  exact hP i

theorem power_capacity_realizes {k p : ℕ} [Fact p.Prime] (f : Part k → ZMod p)
    (hk : 2≤k) (hd : 0<degree f) {m n : ℕ} (hm : 0<m)
    (H : (Fintype.card (Part k)*p+k)*m^(degree f)≤n) :
    Realizes f m n := by
  have hu := finite_profile_upper f hk m hm
  have hc : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2)))
  have hd' : m≤m^(degree f) := by
    conv_lhs => rw [← Nat.pow_one m]
    exact Nat.pow_le_pow_right hm hd
  have hbound : minGround f hk m≤n := hu.trans ((by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc.trans hd')) _ :
     (Fintype.card (Part k)*p)*m^(degree f)+k*Nat.clog 2 m≤(Fintype.card (Part k)*p+k)*m^(degree f)).trans H)
  exact realizes_mono_ground f hk hbound (minGround_realizes f hk m)

theorem binary_threshold_full_classification (k t : ℕ) (ht : 2≤t) (htk : t≤k) :
    let d := degree (thresholdProfile k t)
    (∃ ell, ValidShape k t d ell) ∧ (∀ b ell, ValidShape k t b ell → b≤d) ∧
    (∀ m n, Realizes (thresholdProfile k t) m n → m^d≤(3*k)^d*max 1 n) ∧
    (∀ m n, 0<m → (Fintype.card (Part k)*2+k)*m^d≤n → Realizes (thresholdProfile k t) m n) := by
  let f := thresholdProfile k t
  have hd := threshold_degree_pos k t ht htk
  have hk : 2≤k := ht.trans htk
  exact ⟨(degree_shape_max k t ht htk).1,(degree_shape_max k t ht htk).2,
    fun m n H => profile_family_power_bound f hk hd H,
    fun m n hm H => power_capacity_realizes f hk hd hm H⟩

end CrossOddtown

