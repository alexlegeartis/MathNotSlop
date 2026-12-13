import ResidueMoment
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def fromChoice (c : ℕ) : ℕ := if c=0 then 0 else c+1

theorem weighted_powerful_euler {R : Type*} [CommSemiring R] (T : ℕ) (hT : 0<T)
    (f : ℕ → ℕ → R) :
    (∑ d : {j // j ∈ (Finset.range (T+1)).filter (fun j => Powerful j∧j∣T)},
      ∏ p : T.primeFactors, f p.1 ((d:ℕ).factorization p.1)) =
    ∏ p : T.primeFactors, ∑ c : Fin (T.factorization p.1), f p.1 (fromChoice c.1) := by
  classical
  calc
    _ = ∑ c : exponentChoices T, ∏ p : T.primeFactors,
        f p.1 ((decodeExponent c).factorization p.1) := by
      exact ((divisorChoicesEquiv T hT).symm.sum_comp (fun d => ∏ p : T.primeFactors,
        f p.1 (d.1.factorization p.1))).symm
    _ = ∑ c : exponentChoices T, ∏ p : T.primeFactors, f p.1 (fromChoice (c p).1) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.prod_congr rfl
      intro p _
      rw [decode_factorization]
      simp only [decodeFinsupp,Finsupp.onFinset_apply,dif_pos p.2,fromChoice]
    _ = _ := (Fintype.prod_sum (fun (p : T.primeFactors) (c : Fin (T.factorization p.1)) => f p.1 (fromChoice c.1))).symm

theorem factor_gcd_compatible {T L d u : ℕ} (hT : 0<T) (hL : 0<L) (hd : 0<d)
    (hLT : L∣T) (hdT : d∣T) (hu : 0<u) :
    L.gcd d ∣ u ↔ ∀ p : T.primeFactors,
      min (L.factorization p.1) (d.factorization p.1) ≤ u.factorization p.1 := by
  have hp : 0 < L.gcd d := Nat.gcd_pos_of_pos_left _ hL
  rw [← Nat.factorization_le_iff_dvd hp.ne' hu.ne',Nat.factorization_gcd hL.ne' hd.ne']
  constructor
  · intro h p
    have H := h p.1
    simpa using H
  · intro h p
    by_cases hmem : p∈T.primeFactors
    · simpa using h ⟨p,hmem⟩
    · have hLp := (Nat.factorization_le_iff_dvd hL.ne' hT.ne').2 hLT p
      have hdP := (Nat.factorization_le_iff_dvd hd.ne' hT.ne').2 hdT p
      have he : T.factorization p=0 := Finsupp.notMem_support_iff.mp hmem
      have h0 : L.factorization p=0 := by omega
      simp [h0]

theorem lcm_index_euler {T L d : ℕ} (hT : 0<T) (hL : 0<L) (hd : 0<d)
    (hLT : L∣T) (hdT : d∣T) :
    ∏ p : T.primeFactors, p.1 ^ (d.factorization p.1-L.factorization p.1) = L.lcm d / L := by
  let m := L.lcm d / L
  have hLcm := Nat.lcm_pos hL hd
  have hLdiv : L∣L.lcm d := Nat.dvd_lcm_left L d
  have hprod : m*L=L.lcm d := Nat.div_mul_cancel hLdiv
  have hm : 0<m := by by_contra! h; have h0 : m=0 := Nat.eq_zero_of_le_zero h; rw [h0,zero_mul] at hprod; exact (Nat.ne_of_gt hLcm) hprod.symm
  have hmT : m∣T := (Dvd.intro L hprod).trans (Nat.lcm_dvd hLT hdT)
  have he (p : ℕ) : m.factorization p=d.factorization p-L.factorization p := by
    change (L.lcm d/L).factorization p=_
    rw [Nat.factorization_div hLdiv,Nat.factorization_lcm hL.ne' hd.ne']
    change max (L.factorization p) (d.factorization p)-L.factorization p=_
    omega
  simp_rw [←he]
  have hsub := Nat.primeFactors_mono hmT hT.ne'
  rw [←Finset.attach_eq_univ]
  rw [Finset.prod_attach T.primeFactors (fun p=>p^m.factorization p)]
  calc
    _ = ∏ p ∈ m.primeFactors, p^m.factorization p := by
      symm
      apply Finset.prod_subset hsub
      intro p _ hp
      have h0 : m.factorization p=0 := Finsupp.notMem_support_iff.mp hp
      simp [h0]
    _ = _ := (Nat.prod_primeFactors_pow_factorization hm.ne').symm

theorem modEq_iff_dvd_gap (m a j : ℕ) :
    a ≡ j [MOD m] ↔ m∣a-j+(j-a) := by
  rcases le_total a j with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact Nat.modEq_iff_dvd' h
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact ⟨fun h0 => (Nat.modEq_iff_dvd' h).mp h0.symm,
      fun h0 => ((Nat.modEq_iff_dvd' h).mpr h0).symm⟩

noncomputable def eulerFactor (L u p k : ℕ) : ℝ :=
  if u=0 ∨ min (L.factorization p) k≤u.factorization p then
    (localMomentWeight k : ℝ)/(p:ℝ)^(k-L.factorization p) else 0

theorem divisor_euler_factor {T L d u : ℕ} (hT : 0<T) (hL : 0<L) (hd : 0<d)
    (hLT : L∣T) (hdT : d∣T) :
    (∏ p : T.primeFactors, eulerFactor L u p.1 (d.factorization p.1)) =
      if L.gcd d∣u then (momentWeight d d : ℝ) * (L:ℝ)/(L.lcm d : ℝ) else 0 := by
  classical
  have hc : L.gcd d∣u ↔ ∀ p : T.primeFactors,
    u=0 ∨ min (L.factorization p.1) (d.factorization p.1)≤u.factorization p.1 := by
    by_cases hz : u=0
    · simp [hz]
    · simpa only [hz,false_or] using factor_gcd_compatible hT hL hd hLT hdT (Nat.pos_of_ne_zero hz)
  by_cases h : L.gcd d∣u
  · rw [if_pos h]
    unfold eulerFactor
    simp_rw [if_pos ((hc.mp h) _),Finset.prod_div_distrib]
    have he := lcm_index_euler hT hL hd hLT hdT
    have hcst : (∏ p : T.primeFactors, (p.1:ℝ)^(d.factorization p.1-L.factorization p.1)) =
       ((L.lcm d/L:ℕ):ℝ) := by exact_mod_cast he
    rw [hcst]
    have hW : (∏ p : T.primeFactors, (localMomentWeight (d.factorization p.1):ℝ)) =
        (momentWeight d d : ℝ) := by
      rw [←momentWeight_dvd_eq hT hd hdT]
      push_cast [momentWeight]
      exact Finset.prod_attach T.primeFactors (fun p=>(localMomentWeight (d.factorization p):ℝ))
    rw [hW]
    have hLd : L∣L.lcm d := Nat.dvd_lcm_left L d
    have hpl := Nat.div_mul_cancel hLd
    have hr : ((L.lcm d/L:ℕ):ℝ)*(L:ℝ)=(L.lcm d:ℝ) := by exact_mod_cast hpl
    have hn : (0:ℝ)<L := by exact_mod_cast hL
    have hl : (0:ℝ)<L.lcm d := by exact_mod_cast Nat.lcm_pos hL hd
    have hq : (0:ℝ)<((L.lcm d/L:ℕ):ℝ) := by nlinarith
    apply (div_eq_div_iff hq.ne' hl.ne').mpr
    rw [←hr]
    ring
  · rw [if_neg h]
    have hf : ¬∀ p : T.primeFactors, u=0 ∨ min (L.factorization p.1) (d.factorization p.1) ≤ u.factorization p.1 :=
      fun hp => h (hc.mpr hp)
    push Not at hf
    obtain ⟨p,hp⟩ := hf
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    exact if_neg (fun h => h.elim hp.1 (not_le_of_gt hp.2))

#print axioms weighted_powerful_euler
#print axioms divisor_euler_factor
end ErdosMultiplicity
