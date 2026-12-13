import PositiveEarlySieve
import PositivePrimePacks

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem uniform_cut_from_crt (D L a P H k : ℕ) (s : Finset ℕ) (h : ℕ→ℕ)
    (hLT : L∣D.factorial) (hL : 0<L) (hD : H*L≤D) (hHD : H<D.factorial)
    (hH : 0<H) (hP : 0<P) (hPH : H≤P)
    (hs : ∀ p∈s, p.Prime ∧ P<p ∧ (h p).Prime ∧ h p≤H)
    (hinj : Set.InjOn h s) (hk : k=s.card+1)
    (haux : ∀ p∈s, p^(h p+1)∣L ∧ a ≡ h p + p^h p [MOD p^(h p+1)])
    (hsmall : ∀ p, p.Prime → p≤P → p^(H+1)∣L ∧ p^(H+1)∣a)
    (hLsup : ∀ p : ℕ, p.Prime → P < p → p ∉ s → ¬ p ∣ L)
    (ha : ∀ p∈L.primeFactors, p≤P → p^(L.factorization p)∣a)
    (hSize : (H:ℝ)/P+fullMomentConstant L P*(2/Real.sqrt H)≤ 3/4) :
    1/(4*(L:ℝ)) ≤ cutDensity D k := by
  let T := D.factorial
  let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
  let J := insert 0 (s.image fun p=>h p-1)
  let g (y j : ℕ) := divisorProfile D (y+T-(j+1))
  let C := fullMomentConstant L P
  have hHD' : H≤D := (Nat.le_mul_of_pos_right H hL).trans hD
  have hTr : (0:ℝ)<T := by exact_mod_cast Nat.factorial_pos D
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hU : (U.card:ℝ) = (T:ℝ)/L := by
    have H' := residue_card_exact L a (T/L) hL
    rw [Nat.mul_div_cancel' hLT] at H'
    exact (eq_div_iff hLr.ne').mpr (by exact_mod_cast (show U.card * L=T by rw [H',Nat.div_mul_cancel hLT]))
  have hJ : J⊆Finset.range H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx|hx
    · exact Finset.mem_range.mpr (by omega)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have hh := hs p hp
      exact Finset.mem_range.mpr (by have := hh.2.2.1.pos;omega)
  have hcJ : J.card=k := by
    have inj : Set.InjOn (fun p=>h p-1) s := by
      intro p hp q hq He
      apply hinj hp hq
      have h₁ := (hs p hp).2.2.1.pos
      have h₂ := (hs q hq).2.2.1.pos
      change h p-1=h q-1 at He
      omega
    have hzero : 0∉s.image (fun p=>h p-1) := by
      intro he
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp he
      have hh := (hs p hp).2.2.1.two_le
      omega
    simp [J,Finset.card_insert_of_notMem hzero,Finset.card_image_of_injOn inj,hk]
  have hMem (j : ℕ) : j∈J ↔ j+1=1 ∨ j+1∈s.image h := by
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl|hi)
      · exact Or.inl rfl
      · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hi
        have hh := (hs p hp).2.2.1.pos
        exact Or.inr (Finset.mem_image.mpr ⟨p,hp,by omega⟩)
    · rintro (He|hi)
      · exact Or.inl (by omega)
      · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hi
        exact Or.inr (Finset.mem_image.mpr ⟨p,hp,by omega⟩)
  have hEarly : ((U.filter fun y=> ∃ j∈Finset.range H, ¬(g y j=j+1 ↔ j∈J)).card:ℝ)≤
      (U.card:ℝ)*(H:ℝ)/P := by
    rw [hU]
    apply le_trans _ (early_bad_bound T L a P H s hL hLT hP hHD.le hLsup)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyU,j,hj,hbad⟩ := Finset.mem_filter.mp hy
    have hyL := (Finset.mem_filter.mp hyU).2
    by_contra hb
    apply hbad
    rw [hMem]
    apply prescribed_short_mark D L a y P H (j+1) s h hLT hL hD hHD (by omega)
      (Finset.mem_range.mp hj) hPH hs hinj haux hsmall hyL
    intro p hp hPp hps hds
    apply hb
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp hyU).1,hyL,j,hj,p,?_,hPp,hps,hds.1,hds.2⟩
    exact Nat.mem_primeFactors.mpr ⟨hp,(show p∣p^2 by simp).trans hds.1,(Nat.factorial_pos D).ne'⟩
  have hLate := finite_late_marks_bound D L a P H hL hLT hH hHD' ha
  have hSieve := conditional_offset_sieve U g D H J hJ hHD' ((U.card:ℝ)*(H:ℝ)/P) hEarly
  let G := U.filter fun y => ((Finset.range D).filter fun j=>g y j=j+1).card=k
  rw [hcJ] at hSieve
  have hK : (U.card:ℝ)/4≤G.card := by
    have hu : (0:ℝ)≤U.card := by positivity
    have hp : (0:ℝ)<P := by exact_mod_cast hP
    have hZ := mul_le_mul_of_nonneg_left hSize hu
    change (U.card:ℝ) - (U.card:ℝ)*(H:ℝ)/P - _ ≤ (G.card:ℝ) at hSieve
    rw [mul_add, ←mul_div_assoc, ←mul_assoc] at hZ
    change (∑ j ∈ Finset.Ico H D, (∑ y ∈ U, (g y j:ℝ)^2) / ((j:ℝ)+1)^2) ≤ _ at hLate
    linarith
  have hf : (G.card:ℝ)≤∑ y∈Finset.range T, (profileLevel D k y:ℝ) := by
    have he := period_artificial_anchor D k
    unfold G
    exact_mod_cast (show ((U.filter fun y => ((Finset.range D).filter fun j=>g y j=j+1).card=k).card) ≤
      ∑ y∈Finset.range T, profileLevel D k y by
      rw [←he]
      have hsub : U⊆Finset.range T := Finset.filter_subset _ _
      calc
        _ = ∑ y∈U, (if ((Finset.range D).filter (fun j => g y j=j+1)).card=k then (1:ℕ) else 0) := by simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _))
  unfold cutDensity
  push_cast
  apply (le_div_iff₀ hTr).mpr
  rw [hU] at hK
  calc
    _ = ((T:ℝ)/L)/4 := by ring
    _ ≤ _ := hK.trans hf

#print axioms uniform_cut_from_crt
end ErdosMultiplicity
