import Tilt
import Characteristic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology
namespace Lauritzen

def poissonAtom (lam:ℝ) (a:ℕ) : ℝ := Real.exp (-lam)*lam^a/(a.factorial:ℝ)
lemma poissonAtom_nonneg {lam:ℝ} (h:0≤lam) (a:ℕ) : 0≤poissonAtom lam a := by unfold poissonAtom; positivity
lemma poissonAtom_sum (lam:ℝ) : HasSum (poissonAtom lam) 1 := by
  have H := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
  rw [←Real.exp_eq_exp_ℝ,←Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  apply H.congr_fun
  intro a; unfold poissonAtom; ring

def atomProduct (p:ℕ→ℕ→ℝ) (h:ℕ) : List ℕ→ℝ
  | []=>1
  | a::x=>p h a*atomProduct p (h+1) x

def independentTotal (p:ℕ→ℕ→ℝ) (h d:ℕ) (t:ℤ) : ℝ :=
  if t<0 then 0 else ∑ x∈fiber h d t.toNat,atomProduct p h x

def poissonCF (lam u:ℝ) : ℂ := Complex.exp ((lam:ℂ)*(Complex.exp ((u:ℂ)*Complex.I)-1))
lemma poissonCF_sum (lam u:ℝ) : HasSum (fun a:ℕ=>(poissonAtom lam a:ℂ)*Complex.exp (((a:ℕ):ℂ)*(u:ℂ)*Complex.I)) (poissonCF lam u) := by
  have H := (NormedSpace.expSeries_div_hasSum_exp ((lam:ℂ)*Complex.exp ((u:ℂ)*Complex.I))).mul_left ((Real.exp (-lam):ℝ):ℂ)
  rw [←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,←Complex.exp_add] at H
  have he : (((-lam:ℝ):ℂ)+(lam:ℂ)*Complex.exp ((u:ℂ)*Complex.I))=(lam:ℂ)*(Complex.exp ((u:ℂ)*Complex.I)-1):=by push_cast; ring
  rw [he] at H
  apply H.congr_fun
  intro a; unfold poissonAtom
  rw [mul_pow]
  push_cast
  rw [show (a:ℂ)*(u:ℂ)*Complex.I=(a:ℂ)*((u:ℂ)*Complex.I) by ring,Complex.exp_nat_mul]
  ring

-- Classical finite-product form of integer Fourier inversion for *arbitrary*
-- discrete component distributions. Proof of the general formula is the
-- standard product rule for independent characteristic functions followed
-- by integer Fourier inversion (Duke STA205 Week 9 p.3). This prior does not
-- contain a Poisson limit, uniformity, nor a statement about extreme laws.
def ProductInversionPrior : Prop := ∀ (p:ℕ→ℕ→ℝ) (φ:ℕ→ℝ→ℂ),
    (∀ i a,0≤p i a) → (∀ i,HasSum (p i) 1) →
    (∀ i u,HasSum (fun a:ℕ=>(p i a:ℂ)*Complex.exp ((a:ℂ)*(((i+1:ℕ):ℝ)*u:ℝ)*Complex.I)) (φ i u)) →
    ∀ h d:ℕ,∀ t:ℤ,(independentTotal p h d t:ℂ)=
      (1/((2:ℝ)*Real.pi):ℝ) * (∫ u in -Real.pi..Real.pi,
       (∏ i∈Ico h (h+d),φ i u)*Complex.exp (-(t:ℂ)*(u:ℂ)*Complex.I))

-- The actual weighted finite product is the same factorial weight on each
-- fiber, with common tilted mass factor explicitly accounting for omitted
-- coordinates (h is the number of deleted first coordinates).
lemma atomProduct_poisson (q:ℝ) (h:ℕ) (x:List ℕ) :
   atomProduct (fun i=>poissonAtom (q^(i+1))) h x =
   Real.exp (-moment 0 q h (h+x.length))*q^(stat h x)*weight x := by
  induction x generalizing h with
  | nil => simp [atomProduct,stat,weight,moment]
  | cons a x ih =>
    unfold atomProduct; rw [ih]
    have he : moment 0 q h (h+(a::x).length)=q^(h+1)+moment 0 q (h+1) (h+1+x.length) := by
      simp only [List.length_cons]; unfold moment
      rw [show h+(x.length+1)=h+1+x.length by omega,←sum_Ico_consecutive _ (show h≤h+1 by omega) (by omega : h+1≤h+1+x.length)]
      simp
    rw [he]
    simp only [stat,weight,poissonAtom,neg_add,Real.exp_add,pow_add,pow_mul]
    ring
lemma independentTotal_poisson (q:ℝ) {h n:ℕ} (hn:h≤n) (t:ℤ) :
    independentTotal (fun i=>poissonAtom (q^(i+1))) h (n-h) t = totalPMF q h n t := by
  unfold independentTotal totalPMF
  split_ifs with ht
  · rfl
  · have H : ∀ x∈fiber h (n-h) t.toNat,atomProduct (fun i=>poissonAtom (q^(i+1))) h x =
        (Real.exp (-moment 0 q h n)*q^t.toNat)*weight x := by
      intro x hx
      obtain ⟨hl,hs⟩:=(mem_fiber _ _ _ _).mp hx
      rw [atomProduct_poisson,hl,hs,Nat.add_sub_of_le hn]
    rw [sum_congr rfl H,←mul_sum,coeff]

lemma center_identity (q:ℝ) (h n:ℕ) (t:ℤ) (u:ℝ) :
    (∏ i∈Ico h n,poissonCF (q^(i+1)) ((((i+1:ℕ):ℝ)*u))) * Complex.exp (-(t:ℂ)*(u:ℂ)*Complex.I)=
    psi q h n u*Complex.exp (-(((t:ℝ)-moment 1 q h n):ℝ)*(u:ℂ)*Complex.I) := by
  unfold psi poissonCF
  rw [←Complex.exp_sum,←Complex.exp_add,←Complex.exp_add]
  congr 1
  unfold phaseExp moment
  push_cast
  have he : ∀ i:ℕ,Complex.I*((i:ℂ)+1)*(u:ℂ)=((i:ℂ)+1)*(u:ℂ)*Complex.I:=by intro i; ring
  simp_rw [he,pow_one]
  rw [neg_sub,sub_mul,sub_mul,sum_mul,sum_mul,←add_sub_assoc,←sum_add_distrib,neg_mul,neg_mul,←sub_eq_add_neg]
  congr 1
  apply sum_congr rfl; intro i hi; ring

-- Actual centered inversion, with no asymptotic approximation assumed.
lemma centered_inversion (prior:ProductInversionPrior) {q:ℝ} (hq:0≤q) {h n:ℕ} (hn:h≤n) (t:ℤ) :
    (totalPMF q h n t:ℂ)= (1/((2:ℝ)*Real.pi):ℝ)*(∫ u in -Real.pi..Real.pi,
        psi q h n u*Complex.exp (-(((t:ℝ)-moment 1 q h n):ℝ)*(u:ℂ)*Complex.I)) := by
  have H:=prior (fun i=>poissonAtom (q^(i+1))) (fun i u=>poissonCF (q^(i+1)) ((((i+1:ℕ):ℝ)*u)))
      (fun i a=>poissonAtom_nonneg (pow_nonneg hq _) a) (fun i=>poissonAtom_sum _)
      (fun i u=>by have HH:=poissonCF_sum (q^(i+1)) ((((i+1:ℕ):ℝ)*u)); push_cast at HH ⊢; exact HH) h (n-h) t
  rw [independentTotal_poisson q hn,Nat.add_sub_of_le hn] at H
  simp_rw [center_identity] at H; exact H

end Lauritzen
