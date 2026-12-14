import RichTransfer

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

def triples (n : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard 3

theorem triple_card_le (n : ℕ) : (triples n).card≤n^3 := by
  rw [triples,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow n 3

theorem energy_le_multiplicity (p : Fin n → Point) (u : ℕ)
    (hu : ∀ r, (triplesOf p r).card≤u) :
    (disjointCollisionPairs p).card≤u*n^3 := by
  classical
  let J := triples n
  let S := (J ×ˢ J).filter fun P => actualRadiusSq p P.1=actualRadiusSq p P.2
  have hc : (disjointCollisionPairs p).card≤S.card := by
    apply (Finset.card_le_card (t:=S.image fun P => ({P.1,P.2}:Finset (Finset (Fin n)))) _).trans Finset.card_image_le
    intro E hE
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hxi,hxr⟩ := tuple_collision hx
    refine Finset.mem_image.mpr ⟨({x 0,x 1,x 2},{x 3,x 4,x 5}),Finset.mem_filter.mpr ⟨?_,hxr⟩,rfl⟩
    apply Finset.mem_product.mpr
    constructor
    all_goals apply Finset.mem_powersetCard.mpr
    · refine ⟨Finset.subset_univ _,?_⟩
      have a : x 0 ≠ x 1 := hxi.ne (by decide)
      have b : x 0 ≠ x 2 := hxi.ne (by decide)
      have c : x 1 ≠ x 2 := hxi.ne (by decide)
      simp [Finset.card_insert_of_notMem,a,b,c]
    · refine ⟨Finset.subset_univ _,?_⟩
      have a : x 3 ≠ x 4 := hxi.ne (by decide)
      have b : x 3 ≠ x 5 := hxi.ne (by decide)
      have c : x 4 ≠ x 5 := hxi.ne (by decide)
      simp [Finset.card_insert_of_notMem,a,b,c]
  have hS : S.card≤J.card*u := by
    apply bounded_extensions J S u (fun P hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    intro A hA
    apply le_trans _ (hu (actualRadiusSq p A))
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro P hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp3,hp4⟩ := Finset.mem_filter.mp hp1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp3).2, by simpa [hp2] using hp4.symm⟩
    · intro P hp Q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
  exact hc.trans (hS.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right u (triple_card_le n)))

theorem large_gain_from_unit (p : Fin n → Point) (u : ℕ) (B : ℝ)
    (hB : 0<B) (hu : ∀ r, (triplesOf p r).card≤u)
    (hcap : B≤(n:ℝ)^((1:ℝ)/40))
    (hsmall : 2*B*(u:ℝ)≤(n:ℝ)^2) (hn : 2*B≤(n:ℝ)^5) :
    B≤circleGain p := by
  have he : ((disjointCollisionPairs p).card:ℝ)≤(u:ℝ)*(n:ℝ)^3 := by
    exact_mod_cast energy_le_multiplicity p u hu
  have h0 : 0≤(n:ℝ)^3 := by positivity
  have hm := mul_le_mul_of_nonneg_right hsmall h0
  have hap := mul_le_mul_of_nonneg_left he hB.le
  apply le_min hcap ((le_div_iff₀ (by positivity)).2 _)
  have hex : (n:ℝ)^2*(n:ℝ)^3=(n:ℝ)^5 := by ring
  nlinarith only [hm,hap,hn,hex]

#print axioms energy_le_multiplicity
#print axioms large_gain_from_unit
end
end OSP.Erdos827
