import PutnamCore
import Exchange
import Delta
import Mathlib.Logic.Equiv.Fin.Basic
open Finset Set MvPolynomial
noncomputable section
namespace Stevic
namespace Putnam
variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

theorem map_tot (f : R→+*S) (A : R) (v : ι→R) :
    f (tot A v)=tot (f A) (f ∘ v) := by simp [tot,map_sum,Function.comp_def]
theorem map_lead (f : R→+*S) (b : Bool) (p q : Option ι) (v : ι→R) :
    f (lead b p q v)=lead b p q (f ∘ v) := by
  cases b <;> cases p <;> cases q <;> simp [lead,Function.comp_def]
theorem map_rest (f : R→+*S) (A : R) (p q : Option ι) (v : ι→R) :
    f (rest A p q v)=rest (f A) p q (f ∘ v) := by
  cases p <;> cases q <;> simp [rest,map_tot,Function.comp_def]
theorem map_delta (f : R→+*S) (A : R) (b : Bool) (p q r s : Option ι) (v : ι→R) :
    f (delta A b p q r s v)=delta (f A) b p q r s (f ∘ v) := by
  simp [delta,map_lead,map_rest]

variable {K : Type*} [Field K] [Algebra K ℝ] [DecidableEq ι]

theorem nonzero_at_AI (A : K) (hA : 0≤algebraMap K ℝ A) (b : Bool)
    {p q r s : Option ι} (hpq : p≠q) (hrs : r≠s)
    (hne : ({p,q}:Finset (Option ι))≠{r,s})
    (heff : b=true ∨ p=none ∨ q=none ∨ r=none ∨ s=none)
    {v : ι→ℝ} (hv : AlgebraicIndependent K v) :
    delta (algebraMap K ℝ A) b p q r s v ≠ 0 := by
  let P : MvPolynomial ι K := delta (MvPolynomial.C A) b p q r s MvPolynomial.X
  have he (w : ι→ℝ) : MvPolynomial.aeval w P = delta (algebraMap K ℝ A) b p q r s w := by
    unfold P
    let f : MvPolynomial ι K →+* ℝ := (MvPolynomial.aeval w).toRingHom
    change f _ = _
    rw [map_delta (R:=MvPolynomial ι K) (S:=ℝ) f]
    simp [f,Function.comp_def]
  obtain ⟨w,hw⟩ := witness hA b hpq hrs hne heff
  have hP : P≠0 := by
    intro e
    apply hw
    rw [←he,e,map_zero]
  intro e
  apply hP
  apply hv.eq_zero_of_aeval_eq_zero
  rwa [he]

theorem lead_mem (b : Bool) (p q : Option ι) (v : ι→ℝ) :
    lead b p q v ∈ Algebra.adjoin K (Set.range v) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  refine ⟨lead b p q (MvPolynomial.X : ι→MvPolynomial ι K),?_⟩
  let f : MvPolynomial ι K →+* ℝ := (MvPolynomial.aeval v).toRingHom
  change f _ = _
  rw [map_lead (R:=MvPolynomial ι K) (S:=ℝ) f]
  simp [f,Function.comp_def]

theorem rest_mem (A : K) (p q : Option ι) (v : ι→ℝ) :
    rest (algebraMap K ℝ A) p q v ∈ Algebra.adjoin K (Set.range v) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  refine ⟨rest (MvPolynomial.C A) p q MvPolynomial.X,?_⟩
  let f : MvPolynomial ι K →+* ℝ := (MvPolynomial.aeval v).toRingHom
  change f _ = _
  rw [map_rest (R:=MvPolynomial ι K) (S:=ℝ) f]
  simp [f,Function.comp_def]

def updateValue (A : ℝ) (b : Bool) (p q r s : Option ι) (u : Option ι→ℝ) :=
  raw A b p q u/raw A b r s u

theorem replacement_AI (A : K) (hA : 0≤algebraMap K ℝ A) (b : Bool)
    {p q r s : Option ι} (hpq : p≠q) (hrs : r≠s)
    (hne : ({p,q}:Finset (Option ι))≠{r,s})
    (heff : b=true ∨ p=none ∨ q=none ∨ r=none ∨ s=none)
    {z : ℝ} {v : ι→ℝ} (hpos : ∀ o : Option ι, 0<o.elim z v)
    (hAI : AlgebraicIndependent K (fun o : Option ι=>o.elim z v)) :
    AlgebraicIndependent K (fun o : Option ι=>o.elim
      (updateValue (algebraMap K ℝ A) b p q r s (fun o=>o.elim z v)) v) := by
  let a := lead b p q v
  let c := lead b r s v
  let b₀ := rest (algebraMap K ℝ A) p q v
  let d := rest (algebraMap K ℝ A) r s v
  have hv := hAI.comp some (@Option.some_injective ι)
  have hv' : AlgebraicIndependent K v := by
    change AlgebraicIndependent K v at hv
    exact hv
  have hΔ : a*d-c*b₀≠0 := by
    have H := nonzero_at_AI A hA b hpq hrs hne heff hv'
    unfold delta at H
    simpa [a,c,b₀,d,mul_comm] using H
  have hd : c*z+d≠0 := by
    rw [←raw_eq (algebraMap K ℝ A) b hrs z v]
    exact (raw_pos hA b r s _ hpos).ne'
  let y := updateValue (algebraMap K ℝ A) b p q r s (fun o=>o.elim z v)
  have hy : y=(a*z+b₀)/(c*z+d) := by
    unfold y updateValue a b₀ c d
    rw [raw_eq _ _ hpq,raw_eq _ _ hrs]
  change AlgebraicIndependent K (fun o : Option ι=>o.elim y v)
  apply exchange_frac hAI (lead_mem (K:=K) b p q v) (rest_mem A p q v)
    (lead_mem (K:=K) b r s v) (rest_mem A r s v)
  rw [hy]
  exact (mobius_recover hΔ hd).2.symm

theorem AI_ne_one {σ : Type*} {u : σ→ℝ} (h : AlgebraicIndependent K u) (i : σ) : u i≠1 := by
  intro hi
  have hp := h.eq_zero_of_aeval_eq_zero (MvPolynomial.X i-1) (by simp [hi])
  have he := congrArg (MvPolynomial.eval (fun _ : σ=>(0:K))) hp
  simp at he

end Putnam
end Stevic
