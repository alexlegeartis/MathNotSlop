import Rigidity
import Model
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

-- Equivalence with the ordinary metric definition of a sphere-inscribed
-- regular simplex; the center is in the convex hull as in the main theorem.
def RegularShape (s : Finset E) (n : ℕ) : Prop := s.card=n+1 ∧ (∀ i∈s,sq i=1) ∧
  ∃ D:ℝ,0<D ∧ ∀ i∈s,∀ j∈s,i≠j → sq (i-j)=D

theorem regular_shape_of_gram {s : Finset E} {n : ℕ} (hn : 0<n) (hG : RegularGram s n) : RegularShape s n := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  refine ⟨hG.1,hG.2.1,2+2/(n:ℝ),by positivity,?_⟩
  intro i hi j hj hij
  rw [sq_sub,hG.2.1 i hi,hG.2.1 j hj,hG.2.2 i hi j hj hij]
  ring

theorem regular_gram_of_shape {s : Finset E} {n : ℕ} (hn : 0<n) (hS : RegularShape s n) (h0 : (0:E)∈hull s) : RegularGram s n := by
  obtain ⟨hcard,hR,D,hD,hedges⟩:=hS
  let c := 1-D/2
  have hInner : ∀ i∈s,∀ j∈s,i≠j → ⟪i,j⟫_ℝ=c := by
    intro i hi j hj hij
    have H := hedges i hi j hj hij
    rw [sq_sub,hR i hi,hR j hj] at H
    dsimp [c]; linarith
  obtain ⟨w,hw⟩:=mem_hull_iff.mp h0
  have hwi : ∀ i∈s,(1-c)*w i= -c := by
    intro i hi
    have H := sum_inner_weight (y:=i) hw.2.2
    rw [inner_zero_right] at H
    have He : ∑ j∈s.erase i,w j*⟪i,j⟫_ℝ=c*(1-w i) := by
      have Hs := sum_erase_add _ hi (f:=w)
      rw [hw.2.1] at Hs
      calc
        (∑ j∈s.erase i,w j*⟪i,j⟫_ℝ) = ∑ j∈s.erase i,w j*c := by
          apply sum_congr rfl; intro j hj; rw [hInner i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm]
        _ = _ := by rw [←sum_mul,show (∑ j∈s.erase i,w j)=1-w i by linarith]; ring
    have H' := sum_erase_add _ hi (f:=fun j=>w j*⟪i,j⟫_ℝ)
    rw [H,He,inner_self_sq,hR i hi] at H'
    linarith
  have H := sum_congr (rfl : s=s) hwi
  rw [←mul_sum,hw.2.1,mul_one,sum_const,nsmul_eq_mul,hcard,Nat.cast_add,Nat.cast_one] at H
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hc : c= -(1/(n:ℝ)) := by
    rw [←neg_div]; apply (eq_div_iff hnr.ne').2; linarith
  exact ⟨hcard,hR,fun i hi j hj hij=> (hInner i hi j hj hij).trans hc⟩

theorem equality_shape_iff {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : 0<k) (hkn : k<n)
    {x : E} (hx : x∈hull s) (hfull : affineSpan ℝ (s:Set E)=⊤)
    (hR : ∀ i∈s,sq i≤1) (hr : 0<1-sq x) :
    (∀ z,Sparse s k z → A n k*(1-sq x)≤sq (x-z)) ↔ x=0 ∧ RegularShape s n := by
  rw [equality_iff hcard hk hkn hx hfull hR hr]
  constructor
  · rintro ⟨rfl,hG⟩; exact ⟨rfl,regular_shape_of_gram (by omega) hG⟩
  · rintro ⟨rfl,hS⟩; exact ⟨rfl,regular_gram_of_shape (by omega) hS hx⟩

-- Exact affine independence of the Gram witness: any weighted linear
-- relation whose coefficients sum to zero vanishes coefficient by coefficient.
theorem regular_affineIndependent {s : Finset E} {n : ℕ} (hn : 0<n) (hG : RegularGram s n) : AffineIndependent ℝ (fun i:s=>(i:E)) := by
  apply affineIndependent_iff.mpr
  intro t w hsum hcomb i hi
  have H := congrArg (fun x:E=>⟪(i:E),x⟫_ℝ) hcomb
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at H
  have He : ∑ j∈t.erase i,w j*⟪(i:E),(j:E)⟫_ℝ=(1/(n:ℝ))*w i := by
    have Hs := sum_erase_add _ hi (f:=w)
    rw [hsum] at Hs
    calc
      (∑ j∈t.erase i,w j*⟪(i:E),(j:E)⟫_ℝ) = ∑ j∈t.erase i,w j*(-(1/(n:ℝ))) := by
        apply sum_congr rfl
        intro j hj
        rw [hG.2.2 i i.property j j.property (fun e=>(mem_erase.mp hj).1.symm (Subtype.ext e))]
      _ = _ := by rw [←sum_mul,show (∑ j∈t.erase i,w j) = -w i by linarith]; ring
  have H' := sum_erase_add _ hi (f:=fun j=>w j*⟪(i:E),(j:E)⟫_ℝ)
  rw [H,He,inner_self_sq,hG.2.1 i i.property] at H'
  have heq : w i*(1+1/(n:ℝ))=0 := by linarith
  exact (mul_eq_zero.mp heq).resolve_right (by positivity)

theorem regular_full {s : Finset E} {n : ℕ} (hn : 0<n) (hG : RegularGram s n) (hd : Module.finrank ℝ E=n) : affineSpan ℝ (s:Set E)=⊤ := by
  have hI := regular_affineIndependent hn hG
  have H := (hI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by rw [Fintype.card_coe,hG.1,hd])
  have H' : Set.range (fun i:s=>(i:E))=(s:Set E) := by ext x; simp
  rw [H'] at H; exact H

end BF
