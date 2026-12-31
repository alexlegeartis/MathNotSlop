import Push
open scoped BigOperators Topology
open Filter Set Function Finset
namespace Junk
noncomputable section

def Supported (K : ℤ) (p : Law ℤ) : Prop := ∀ i, K < |i| → p i=0

theorem Law.exists_pos {A : Type*} (p : Law A) : ∃ i, 0<p i := by
  by_contra! h
  have H (i : A) : p i=0 := le_antisymm (h i) (p.nonneg i)
  have he : (p : A→ℝ) = fun _ => 0 := funext H
  have ht := p.total
  change (∑' i, p i)=1 at ht
  simp [H] at ht

theorem pos_of_support {K : ℤ} {p : Law ℤ} (h : Supported K p) {i : ℤ} (hi : 0<p i) : |i|≤K :=
  le_of_not_gt (fun e => hi.ne' (h i e))

theorem inj_interval {K : ℤ} {N : ℕ} (h : 2*K<(N:ℤ)) :
    InjOn (fun i : ℤ => (i:ZMod N)) (Set.Icc (-K) K) := by
  intro i hi j hj e
  apply cast_eq_of_abs_lt _ e
  have hi' : -K ≤ i ∧ i ≤ K := hi
  have hj' : -K ≤ j ∧ j ≤ K := hj
  rw [abs_lt]
  omega

/-- All positive shifts in the cyclic mixing distribution have representatives
    in the difference of the original supports. -/
theorem finite_shift_support {N : ℕ} [NeZero N] {K : ℤ} (p q : Law ℤ)
    (hp : Supported K p) (hq : Supported K q) (r : Law (ZMod N))
    (h : ∀ k, residue N p k=conv (residue N q) r k) :
    ∀ u, 0<r u → ∃ z : ℤ, |z|≤2*K ∧ (z:ZMod N)=u := by
  classical
  obtain ⟨q0,hq0⟩ := q.exists_pos
  have hQ : 0<residue N q (q0:ZMod N) := by
    change 0<∑' i, fiber (fun i : ℤ => (i:ZMod N)) q (q0:ZMod N) i
    have H := (fiber_summable (fun i : ℤ => (i:ZMod N)) q (q0:ZMod N)).le_tsum q0
      (fun i _ => fiber_nonneg _ _ _ _)
    have H' : q q0 ≤ ∑' i, fiber (fun i : ℤ => (i:ZMod N)) q (q0:ZMod N) i := by simpa [fiber] using H
    exact hq0.trans_le H'
  intro u hu
  have H : 0<residue N p ((q0:ZMod N)+u) := by
    rw [h,conv,tsum_fintype]
    have H := Finset.single_le_sum (f:=fun i => residue N q i*r (((q0:ZMod N)+u)-i))
      (fun i _ => mul_nonneg ((residue N q).nonneg i) (r.nonneg _))
      (mem_univ (q0:ZMod N))
    simpa using (mul_pos hQ hu).trans_le (by simpa using H)
  obtain ⟨x,hx,hxe⟩ := residue_pos_has_rep p H
  refine ⟨x-q0,?_,?_⟩
  · have H1 := pos_of_support hp hx
    have H2 := pos_of_support hq hq0
    rw [abs_le] at *
    omega
  · simp [Int.cast_sub,hxe]

def boundedLift (N : ℕ) [NeZero N] (K : ℤ) (r : Law (ZMod N)) (z : ℤ) : ℝ :=
  if |z|≤2*K then r (z:ZMod N) else 0

theorem boundedLift_nonneg {N : ℕ} [NeZero N] (K : ℤ) (r : Law (ZMod N)) (z : ℤ) :
    0≤boundedLift N K r z := by
  unfold boundedLift; split <;> simp [r.nonneg]

theorem boundedLift_summable {N : ℕ} [NeZero N] (K : ℤ) (r : Law (ZMod N)) :
    Summable (boundedLift N K r) := by
  apply summable_of_ne_finset_zero (s:=Finset.Icc (-2*K) (2*K))
  intro z hz
  have H : ¬ |z|≤2*K := by simpa [abs_le,Finset.mem_Icc,neg_mul] using hz
  simp [boundedLift,H]

theorem boundedLift_total {N : ℕ} [NeZero N] {K : ℤ} (hN : 4*K < (N:ℤ))
    (r : Law (ZMod N)) (hr : ∀ u, 0<r u → ∃ z : ℤ, |z|≤2*K ∧ (z:ZMod N)=u) :
    ∑' z, boundedLift N K r z=1 := by
  classical
  let S : Finset ℤ := Finset.Icc (-2*K) (2*K)
  have hS (z : ℤ) : z∈S ↔ |z|≤2*K := by simp [S,abs_le,neg_mul]
  have hinj : InjOn (fun z : ℤ => (z:ZMod N)) (S:Set ℤ) := by
    simpa [S,Finset.coe_Icc,neg_mul] using (inj_interval (N:=N) (K:=2*K) (by linarith [hN]))
  rw [tsum_eq_sum (s:=S) (fun z hz => by simp [boundedLift,← hS,hz])]
  have H : ∑ z∈S,boundedLift N K r z=∑ z∈S,r (z:ZMod N) := by
    apply sum_congr rfl
    intro z hz; simp [boundedLift,(hS z).mp hz]
  rw [H,← Finset.sum_image (f:=r) hinj,← r.finite_total]
  apply sum_subset (subset_univ _)
  intro u _ hu
  by_contra hn
  have hpos : 0<r u := lt_of_le_of_ne (r.nonneg u) (Ne.symm hn)
  obtain ⟨z,hz,he⟩ := hr u hpos
  exact hu (mem_image.mpr ⟨z,(hS z).mpr hz,he⟩)

/-- On |x|≤4K, reduction and the bounded lift give the same coefficient
    when N>6K. -/
theorem boundedLift_unwrap {N : ℕ} [NeZero N] {K : ℤ} (hN : 6*K < (N:ℤ))
    (r : Law (ZMod N)) (hr : ∀ u, 0<r u → ∃ z : ℤ, |z|≤2*K ∧ (z:ZMod N)=u)
    {x : ℤ} (hx : |x|≤4*K) : boundedLift N K r x=r (x:ZMod N) := by
  by_cases h : |x|≤2*K
  · simp [boundedLift,h]
  · have H : r (x:ZMod N)=0 := by
      by_contra hh
      obtain ⟨z,hz,he⟩ := hr _ (lt_of_le_of_ne (r.nonneg _) (Ne.symm hh))
      have hzx : z=x := cast_eq_of_abs_lt (by rw [abs_le] at hx hz; rw [abs_lt]; omega) he
      exact h (hzx ▸ hz)
    simp [boundedLift,h,H]

theorem single_period_lift {N : ℕ} [NeZero N] {K : ℤ} (hK : 1≤K)
    (hN : 6*K<(N:ℤ)) (p q : Law ℤ) (hp : Supported K p) (hq : Supported K q)
    (r : Law (ZMod N)) (h : ∀ k, residue N p k=conv (residue N q) r k) :
    ∃ R : Law ℤ, ∀ k, p k=conv q R k := by
  have hr := finite_shift_support p q hp hq r h
  let R : Law ℤ := ⟨boundedLift N K r,boundedLift_nonneg K r,
    boundedLift_summable K r,boundedLift_total (by linarith) r hr⟩
  refine ⟨R,?_⟩
  intro k
  by_cases hk : |k|≤3*K
  · have Hp : residue N p (k:ZMod N)=p k := by
      refine residue_eq_on_inj_support p (S:=Set.Icc (-3*K) (3*K)) ?_ ?_ ?_
      · intro i hi
        apply hp
        rw [Set.mem_Icc] at hi
        rw [lt_abs]
        omega
      · simpa [neg_mul] using (inj_interval (N:=N) (K:=3*K) (by linarith))
      · rw [Set.mem_Icc]
        rw [abs_le] at hk
        omega
    rw [← Hp,h,residue_conv,conv]
    congr 1
    funext i
    by_cases hi : |i|≤K
    · congr 1
      symm
      exact boundedLift_unwrap hN r hr (by rw [abs_le] at hi hk ⊢; omega)
    · simp [hq i (lt_of_not_ge hi)]
  · have Hpk : p k=0 := hp k (by omega)
    have Hq (i : ℤ) : q i * R (k-i)=0 := by
      by_cases hi : |i|≤K
      · have hk' : ¬ |k-i|≤2*K := by
          intro H
          apply hk
          rw [abs_le] at hi H ⊢
          omega
        simp [R,boundedLift,hk']
      · simp [hq i (lt_of_not_ge hi)]
    simp [Hpk,conv,Hq]

theorem single_period_criterion {N : ℕ} [NeZero N] {K : ℤ} (hK : 1≤K)
    (hN : 6*K<(N:ℤ)) (p q : Law ℤ) (hp : Supported K p) (hq : Supported K q)
    (h : FinTest (residue N p) (residue N q)) :
    ∃ r : Law ℤ, ∀ k, p k=conv q r k := by
  obtain ⟨r,hr⟩ := finite_criterion _ _ h
  exact single_period_lift hK hN p q hp hq r hr

end
end Junk

