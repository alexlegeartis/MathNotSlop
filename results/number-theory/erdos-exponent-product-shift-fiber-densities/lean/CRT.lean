import Limit

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

def rep (D r : ℕ) : ℕ := if r%D=0 then D else r%D

theorem rep_pos {D : ℕ} (hD : 0<D) (r : ℕ) : 0 < rep D r := by
  unfold rep; split <;> omega
theorem rep_le {D : ℕ} (hD : 0<D) (r : ℕ) : rep D r ≤ D := by
  unfold rep
  split
  · exact le_rfl
  · exact (Nat.mod_lt _ hD).le

theorem rep_modEq {D : ℕ} (hD : 0<D) (r : ℕ) : rep D r ≡ r [MOD D] := by
  unfold rep
  split
  · simp [Nat.ModEq]; symm; assumption
  · exact Nat.mod_modEq _ _

theorem modEq_unique_positive {D a b : ℕ} (ha : 0<a) (hb : 0<b) (haD : a≤D) (hbD : b≤D)
    (h : a ≡ b [MOD D]) : a=b := by
  by_cases ha' : a=D
  · subst a
    by_cases hb' : b=D
    · exact hb'.symm
    · have hlt : b<D := by omega
      simp [Nat.ModEq,Nat.mod_eq_of_lt hlt] at h
      omega
  · have hlt : a<D := by omega
    by_cases hb' : b=D
    · subst b
      simp [Nat.ModEq,Nat.mod_eq_of_lt hlt] at h
      omega
    · have hb'' : b<D := by omega
      simpa [Nat.ModEq,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hb''] using h

theorem residue_density {D : ℕ} (hD : 0<D) (r : ℕ) :
    HasDensity (fun m => m ≡ r [MOD D]) (1/(D:ℝ)) := by
  have hh := freq_periodic (fun m => m≡r [MOD D]) D hD (fun n => Nat.add_modulus_modEq_iff)
  have he : freq D (fun m => m≡r [MOD D]) = 1/(D:ℝ) := by
    rw [freq_card]
    have hset : sample D (fun m => m ≡ r [MOD D]) = {rep D r-1} := by
      ext n
      simp only [mem_sample,Finset.mem_singleton]
      have hp := rep_pos hD r
      have hle := rep_le hD r
      have hmod := rep_modEq hD r
      constructor
      · intro ⟨hn,hm⟩
        have h := modEq_unique_positive (by omega : 0<n+1) hp (by omega) hle (hm.trans hmod.symm)
        omega
      · intro hn
        have he : n+1=rep D r := by omega
        exact ⟨by omega,he.symm ▸ hmod⟩
    rw [hset,Finset.card_singleton,Nat.cast_one]
  simpa only [he] using hh

theorem density_congr {P Q : ℕ → Prop} {b : ℝ} (h : HasDensity P b) (he : ∀ m, P m ↔ Q m) : HasDensity Q b := by
  have hfun : P=Q := funext fun m => propext (he m)
  rw [← hfun]
  exact h

theorem density_false : HasDensity (fun _ => False) 0 := by
  unfold HasDensity
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)) using 1
  funext X
  simp [freq,avg]

def residues {ι : Type*} (p L r : ι → ℕ) (m : ℕ) : Prop :=
  ∀ i, m ≡ r i [MOD p i ^ L i]

noncomputable def mass {ι : Type*} [Fintype ι] (p L : ι → ℕ) : ℝ :=
  ∏ i, 1/(p i:ℝ)^L i

theorem mass_pos {ι : Type*} [Fintype ι] (p L : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    0 < mass p L := by
  unfold mass
  exact Finset.prod_pos fun i _ => one_div_pos.mpr (pow_pos (by exact_mod_cast (hp i).pos) _)

theorem product_modEq_iff {ι : Type*} [Fintype ι] (p L : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (a b : ℕ) :
    a ≡ b [MOD ∏ i, p i ^ L i] ↔ ∀ i, a ≡ b [MOD p i ^ L i] := by
  classical
  constructor
  · intro h i
    exact h.of_dvd (Finset.dvd_prod_of_mem (fun j => p j^L j) (mem_univ i))
  · intro h
    obtain hab | hba := le_total a b
    · rw [Nat.modEq_iff_dvd' hab,prod_pow_dvd_iff p hp hinj]
      exact fun i => (h i).dvd'
    · symm
      rw [Nat.modEq_iff_dvd' hba,prod_pow_dvd_iff p hp hinj]
      exact fun i => (h i).symm.dvd'

theorem residues_density {ι : Type*} [Fintype ι] (p L r : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    HasDensity (residues p L r) (mass p L) := by
  classical
  let c := Nat.chineseRemainderOfFinset r (fun i => p i^L i) (Finset.univ : Finset ι)
    (fun i _ => pow_ne_zero _ (hp i).ne_zero)
    (fun i _ j _ hij => pairwise_prime_pow p hp hinj L hij)
  let D := ∏ i, p i^L i
  have hD : 0<D := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
  have he : ∀ m, (m ≡ c.val [MOD D]) ↔ residues p L r m := by
    intro m
    rw [product_modEq_iff p L hp hinj]
    unfold residues
    constructor
    · intro h i
      exact (h i).trans (c.property i (mem_univ _))
    · intro h i
      exact (h i).trans (c.property i (mem_univ _)).symm
  have hd := density_congr (residue_density hD c.val) he
  have hm : mass p L = 1/(D:ℝ) := by
    unfold mass D
    rw [Finset.prod_div_distrib]
    simp [Nat.cast_prod,Nat.cast_pow]
  simpa only [hm] using hd

noncomputable def condProb (p L r k a : ℕ) : ℝ :=
    if r ≡ k [MOD p^min L a] then 1/(p:ℝ)^(a-L) else 0

theorem condProb_nonneg (p L r k a : ℕ) : 0≤condProb p L r k a := by
  unfold condProb
  split <;> positivity

theorem condProb_le (p L r k a : ℕ) : condProb p L r k a ≤ 1/(p:ℝ)^(a-L) := by
  unfold condProb
  split
  · exact le_rfl
  · positivity

theorem condProb_unassigned (p r k a : ℕ) :
    condProb p 0 r k a = 1/(p:ℝ)^a := by
  simp [condProb,Nat.modEq_one]

theorem two_residue_compat (p L r k a m : ℕ) (h : r ≡ k [MOD p^min L a]) :
    (m ≡ r [MOD p^L] ∧ m ≡ k [MOD p^a]) ↔
      m ≡ (if a≤L then r else k) [MOD p^max L a] := by
  by_cases ha : a≤L
  · simp only [ha, if_true,max_eq_left ha,min_eq_right ha] at h ⊢
    exact ⟨And.left,fun hh => ⟨hh,(hh.of_dvd (pow_dvd_pow _ ha)).trans h⟩⟩
  · have hL : L≤a := by omega
    simp only [ha,if_false,max_eq_right hL,min_eq_left hL] at h ⊢
    exact ⟨And.right,fun hh => ⟨(hh.of_dvd (pow_dvd_pow _ hL)).trans h.symm,hh⟩⟩

theorem two_residue_necessary (p L r k a m : ℕ)
    (h₁ : m ≡ r [MOD p^L]) (h₂ : m ≡ k [MOD p^a]) : r ≡ k [MOD p^min L a] :=
  (h₁.of_dvd (pow_dvd_pow _ (min_le_left _ _))).symm.trans (h₂.of_dvd (pow_dvd_pow _ (min_le_right _ _)))

theorem mass_cond_compat {ι : Type*} [Fintype ι] (p L r a : ι → ℕ) (k : ℕ)
    (hp : ∀ i, (p i).Prime) (h : ∀ i, r i ≡ k [MOD p i^min (L i) (a i)]) :
    mass p (fun i => max (L i) (a i)) = mass p L * ∏ i, condProb (p i) (L i) (r i) k (a i) := by
  unfold mass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [condProb,if_pos (h i)]
  have he : max (L i) (a i) = L i+(a i-L i) := by omega
  change 1/(p i:ℝ)^max (L i) (a i) = _
  rw [he,pow_add]
  ring

theorem conditioned_residues_density {ι : Type*} [Fintype ι] (p L r a : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (k : ℕ) :
    HasDensity (fun m => residues p L r m ∧ residues p a (fun _ => k) m)
      (mass p L * ∏ i, condProb (p i) (L i) (r i) k (a i)) := by
  classical
  by_cases h : ∀ i, r i ≡ k [MOD p i ^ min (L i) (a i)]
  · rw [← mass_cond_compat p L r a k hp h]
    apply density_congr (residues_density p (fun i => max (L i) (a i))
        (fun i => if a i≤L i then r i else k) hp hinj)
    intro m
    unfold residues
    constructor
    · intro hm
      exact ⟨fun i => ((two_residue_compat _ _ _ _ _ _ (h i)).mpr (hm i)).1,
        fun i => ((two_residue_compat _ _ _ _ _ _ (h i)).mpr (hm i)).2⟩
    · intro hm i
      exact (two_residue_compat _ _ _ _ _ _ (h i)).mp ⟨hm.1 i,hm.2 i⟩
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hz : (∏ i, condProb (p i) (L i) (r i) k (a i))=0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [condProb,hi])
    rw [hz,mul_zero]
    apply density_congr density_false
    intro m
    simp only [false_iff]
    intro hm
    exact hi (two_residue_necessary _ _ _ _ _ _ (hm.1 i) (hm.2 i))

noncomputable def vcap (s : ℕ) {ι : Type*} [Fintype ι] (p : ι → ℕ) (B k m : ℕ) : ℝ :=
    ∏ i, ∑ a : Fin B, if m ≡ k [MOD p i^(a:ℕ)] then w s a else 0

theorem vcap_nonneg (s : ℕ) {ι : Type*} [Fintype ι] (p : ι → ℕ) (B k m : ℕ) :
    0≤vcap s p B k m := by
  unfold vcap
  apply Finset.prod_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro a ha
  split <;> first | exact w_nonneg _ _ | positivity

theorem conditioned_vcap_expand (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p L r : ι → ℕ) (B k m : ℕ) :
    ind (residues p L r m)*vcap s p B k m =
      ∑ a : ι → Fin B, weight s (fun i => (a i:ℕ)) *
        ind (residues p L r m ∧ residues p (fun i => (a i:ℕ)) (fun _ => k) m) := by
  classical
  unfold vcap
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hE : residues p L r m
  · rw [ind_eq_one hE,one_mul]
    by_cases hM : residues p (fun i => (a i:ℕ)) (fun _ => k) m
    · rw [ind_eq_one ⟨hE,hM⟩,mul_one]
      unfold weight
      exact Finset.prod_congr rfl (fun i _ => if_pos (hM i))
    · rw [ind_eq_zero (fun he => hM he.2),mul_zero]
      unfold residues at hM
      push_neg at hM
      obtain ⟨i,hi⟩ := hM
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  · rw [ind_eq_zero hE,zero_mul,ind_eq_zero (fun h => hE h.1),mul_zero]

theorem conditioned_vcap_mean (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p L r : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (B k : ℕ) :
    Tendsto (fun X => avg X (fun m => ind (residues p L r m)*vcap s p B k m)) atTop
      (𝓝 (mass p L * ∏ i, ∑ a : Fin B, w s a*condProb (p i) (L i) (r i) k a)) := by
  simp_rw [conditioned_vcap_expand,avg_sum,avg_mul]
  have h := tendsto_finset_sum (Finset.univ : Finset (ι → Fin B)) (fun a _ =>
    (conditioned_residues_density p L r (fun i => (a i:ℕ)) hp hinj k).const_mul
      (weight s (fun i => (a i:ℕ))))
  have he :
      (∑ a : ι→Fin B, weight s (fun i => (a i:ℕ)) *
        (mass p L * ∏ i, condProb (p i) (L i) (r i) k (a i:ℕ))) =
      mass p L * ∏ i, ∑ a : Fin B, w s a*condProb (p i) (L i) (r i) k a := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    unfold weight
    rw [Finset.prod_mul_distrib]
    ring
  rw [he] at h
  exact h

#print axioms residues_density
#print axioms conditioned_vcap_mean
end ErdosShift
