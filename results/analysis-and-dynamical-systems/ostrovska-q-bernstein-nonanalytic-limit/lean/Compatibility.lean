import Sampling
import Ideal
open Filter Set Finset Polynomial
open scoped Topology BigOperators Polynomial
noncomputable section
namespace QB

-- All simultaneous repeated interior samples must receive zero.
def Repeated (q : ℝ) (x : ℝ) : Prop := ∃ n m k l : ℕ,
  0<k ∧ k<n ∧ 0<l ∧ l<m ∧ n<m ∧ x=node q n k ∧ x=node q m l

def Good (q : ℝ) (M : ℕ) (t : ℕ→ℝ) (f : ℝ→ℝ) : Prop := Continuous f ∧
  f 0=0 ∧ (∀ l≤M,f (invPow q l)=0) ∧
  (∀ x, Repeated q x → f x=0) ∧ (∀ j, f (t j)=Real.sqrt (t j))

def Bound (q : ℝ) (M : ℕ) : Prop :=
    (∀ n m k l : ℕ, 0<k → k<n → 0<l → l<m → n<m →
       node q n k=node q m l → k≤M ∧ l≤M) ∧
    (∀ n k l : ℕ, 0<k → k<n → node q n k=invPow q l → n≤M ∧ l≤M)

theorem bound_exists {q : ℝ} (hq : 1<q) : ∃ M, Bound q M := collision_bound hq

theorem interior_of_node {q : ℝ} (hq : 1<q) {n k : ℕ} (hk : k≤n)
    (h0 : 0<node q n k) (h1 : node q n k < 1) : 0<k ∧ k<n := by
  have hk0 : 0<k := by
    by_contra! h
    have H : k=0 := by omega
    rw [H,node_zero] at h0; linarith
  refine ⟨hk0,?_⟩
  by_contra! h
  have H : k=n := by omega
  rw [H,node_diag hq (by omega)] at h1; linarith

theorem node_injective {q : ℝ} (hq : 1<q) {n k l : ℕ} (hn : 0<n)
    (heq : node q n k=node q n l) : k=l := by
  unfold node at heq
  have H := (div_left_inj' (ne_of_gt (hp q hq n hn))).mp heq
  have H' : q^k=q^l := by linarith
  exact (pow_right_strictMono₀ hq).injective H'

theorem weight_conditions {q : ℝ} {M : ℕ} (R : ℝ[X]) :
  (∀ i≤M, ((weight q M)*R).coeff i=0) ∧ ((weight q M)*R).eval 0=0 ∧
      (∀ l≤M, ((weight q M)*R).eval (invPow q l)=0) := by
  refine ⟨fun i hi=>weight_low q M R i hi,?_,?_⟩
  · rw [eval_mul,weight_zero_of (Or.inl rfl),zero_mul]
  · intro l hl; rw [eval_mul,weight_zero_of (Or.inr ⟨l,hl,rfl⟩),zero_mul]

theorem coord_nodeJ {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {P : ℝ[X]}
    (hP : ∀ i≤M,P.coeff i=0) (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0)
    {t : ℕ→ℝ} {f : ℝ→ℝ} (hf : Good q M t f) {n k : ℕ} (hn : 0<n) (hk : k≤n)
    (hD : P.natDegree≤n) (hj : node q n k∈J q) :
    f (node q n k)=0 ∧ P.eval (node q n k)=0 ∧ coord q n k P=0 := by
  by_cases hk0 : k=0
  · subst k
    rw [node_zero,hf.2.1,hP0,coord_low (Nat.zero_le M) hP]
    exact ⟨rfl,rfl,rfl⟩
  by_cases hkn : k=n
  · subst k
    rw [node_diag hq hn,coord_diag hq hD]
    have h1 : invPow q 0=1 := by simp [invPow]
    rw [←h1,hf.2.2.1 0 (Nat.zero_le M),hPJ 0 (Nat.zero_le M)]
    exact ⟨rfl,rfl,rfl⟩
  have hkI : 0<k := by omega
  have hkN : k<n := by omega
  rcases hj with hj|⟨l,hl⟩
  · have H := node_pos hq hn hkI
    rw [hj] at H; linarith
  · have hb := hB.2 n k l hkI hkN hl.symm
    rw [←hl,hf.2.2.1 l hb.2,hPJ l hb.2,coord_low (show k≤M by omega) hP]
    exact ⟨rfl,rfl,rfl⟩

theorem old_nodeJ {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {P : ℝ[X]}
    (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0)
    {t : ℕ→ℝ} {f : ℝ→ℝ} (hf : Good q M t f) {n k : ℕ} (hk : k≤n) (hj : node q n k∈J q) :
    f (node q n k)=P.eval (node q n k) := by
  by_cases hk0 : k=0
  · subst k; rw [node_zero,hf.2.1,hP0]
  by_cases hkn : k=n
  · subst k; rw [node_diag hq (by omega)]
    have h1 : invPow q 0=1 := by simp [invPow]
    rw [←h1,hf.2.2.1 0 (Nat.zero_le M),hPJ 0 (Nat.zero_le M)]
  rcases hj with hj|⟨l,hl⟩
  · have H := node_pos hq (show 0<n by omega) (show 0<k by omega)
    rw [hj] at H; linarith
  · have hb := hB.2 n k l (by omega) (by omega) hl.symm
    rw [←hl,hf.2.2.1 l hb.2,hPJ l hb.2]

theorem coord_conflict {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {P : ℝ[X]}
    (hP : ∀ i≤M,P.coeff i=0) (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0)
    {t : ℕ→ℝ} {f : ℝ→ℝ} (hf : Good q M t f) {n m k l : ℕ} (hNm : m<n)
    (hk : k≤n) (hl : l≤m) (hD : P.natDegree≤n) (heq : node q n k=node q m l) :
    f (node q n k)=coord q n k P := by
  by_cases h : node q n k∈J q
  · obtain ⟨h0,h1,h2⟩ := coord_nodeJ hq hB hP hP0 hPJ hf (show 0<n by omega) hk hD h
    rw [h0,h2]
  have h0 : 0<node q n k := by
    have hn0 := node_nonneg hq n k
    by_contra! H
    exact h (Or.inl (by linarith))
  have h1 : node q n k < 1 := by
    have hn1 := node_le_one hq hk
    by_contra! H
    apply h; right; use 0; simp [invPow]; linarith
  obtain ⟨hk0,hkN⟩ := interior_of_node hq hk h0 h1
  rw [heq] at h0 h1
  obtain ⟨hl0,hlM⟩ := interior_of_node hq hl h0 h1
  have bound := hB.1 m n l k hl0 hlM hk0 hkN hNm heq.symm
  have hrep : Repeated q (node q n k) := ⟨m,n,l,k,hl0,hlM,hk0,hkN,hNm,heq,rfl⟩
  rw [hf.2.2.2.1 _ hrep,coord_low bound.2 hP]

theorem coord_equal {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {P : ℝ[X]}
    (hP : ∀ i≤M,P.coeff i=0) (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0)
    {t : ℕ→ℝ} {f : ℝ→ℝ} (hf : Good q M t f) {n m k l : ℕ} (hn : 0<n) (hm : 0<m)
    (hk : k≤n) (hl : l≤m) (hD : P.natDegree≤n) (hD' : P.natDegree≤m)
    (heq : node q n k=node q m l) : coord q n k P=coord q m l P := by
  by_cases hj : node q n k∈J q
  · obtain ⟨_,_,h2⟩ := coord_nodeJ hq hB hP hP0 hPJ hf hn hk hD hj
    rw [heq] at hj
    obtain ⟨_,_,h2'⟩ := coord_nodeJ hq hB hP hP0 hPJ hf hm hl hD' hj
    rw [h2,h2']
  · have h0 : 0<node q n k := by
      have hn0 := node_nonneg hq n k
      by_contra! H0; exact hj (Or.inl (by linarith))
    have h1 : node q n k < 1 := by
      have hn1 := node_le_one hq hk
      by_contra! H1
      apply hj; right; use 0; simp [invPow]; linarith
    obtain ⟨hk0,hkN⟩ := interior_of_node hq hk h0 h1
    rw [heq] at h0 h1
    obtain ⟨hl0,hlM⟩ := interior_of_node hq hl h0 h1
    rcases lt_trichotomy n m with H|rfl|H
    · obtain ⟨hb1,hb2⟩ := hB.1 n m k l hk0 hkN hl0 hlM H heq
      rw [coord_low hb1 hP,coord_low hb2 hP]
    · have hkl := node_injective hq hn heq
      subst l; rfl
    · obtain ⟨hb1,hb2⟩ := hB.1 m n l k hl0 hlM hk0 hkN H heq.symm
      rw [coord_low hb2 hP,coord_low hb1 hP]

end QB
