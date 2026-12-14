import RadiusEnergy
import HeavyRadii

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

theorem multiplicity_bound_by_pairs (p : Fin n → Point) (r : ℝ) (hn : 0<n)
    (inj : Function.Injective p)
    (g : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3) :
    (triplesOf p r).card ≤ 2*n^2 := by
  classical
  let S := (Finset.univ : Finset (Fin 3→Fin n)).filter fun x => Function.Injective x ∧ actualRadiusSq p {x 0,x 1,x 2}=r
  have hcard : (triplesOf p r).card≤S.card := by
    apply (Finset.card_le_card (t:=S.image fun x => ({x 0,x 1,x 2}:Finset (Fin n))) _).trans Finset.card_image_le
    intro T hT
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hT
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp h₁).2
    let x : Fin 3→Fin n := ![a,b,c]
    have xi : Function.Injective x := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [x,hab,hab.symm,hac,hac.symm,hbc,hbc.symm] at h ⊢
    have hx : actualRadiusSq p {x 0,x 1,x 2}=r := by simpa [x,←he] using h₂
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xi,hx⟩,by simpa [x] using he.symm⟩
  apply hcard.trans
  have hb : S.card≤2*n^(3-((∅ : Finset (Fin 3)).card+1)) := by
    apply count_completions S ∅ 0 (by simp) (fun _ => ⟨0,hn⟩) 2 (by simp)
    intro x hx
    obtain ⟨_,xi,hx⟩ := Finset.mem_filter.mp hx
    refine ⟨Finset.univ.filter (fun z => z ≠ x 1 ∧ z ≠ x 2 ∧ actualRadiusSq p {z,x 1,x 2}=r),?_,?_⟩
    · exact at_most_two_radius_completions p inj _ (radius_is_derived p g) noFour _ _ r (xi.ne (by decide))
    · intro y hy hj
      obtain ⟨_,yi,hr⟩ := Finset.mem_filter.mp hy
      rw [←hj 1 (by decide),←hj 2 (by decide)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yi.ne (by decide),yi.ne (by decide),hr⟩
  simpa using hb

def radii (p : Fin n → Point) := (triples n).image (actualRadiusSq p)

theorem exact_mass (p : Fin n → Point) :
    (∑ r ∈ radii p, (triplesOf p r).card)=(triples n).card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image.mpr ⟨a,ha,rfl⟩)

theorem energy_squared_counts (p : Fin n → Point) :
    (disjointCollisionPairs p).card ≤ ∑ r ∈ radii p,(triplesOf p r).card^2 := by
  classical
  let F := (radii p).biUnion (fun r => triplesOf p r ×ˢ triplesOf p r)
  have hA : (disjointCollisionPairs p).card ≤ F.card := by
    apply (Finset.card_le_card (t:=F.image fun (P : Finset (Fin n) × Finset (Fin n)) => ({P.1,P.2}:Finset (Finset (Fin n)))) _).trans
      Finset.card_image_le
    intro E hE
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hxi,hxr⟩ := tuple_collision hx
    let A : Finset (Fin n):= {x 0,x 1,x 2}
    let B : Finset (Fin n):= {x 3,x 4,x 5}
    refine Finset.mem_image.mpr ⟨(A,B),?_,rfl⟩
    have a : x 0 ≠ x 1 := hxi.ne (by decide)
    have b : x 0 ≠ x 2 := hxi.ne (by decide)
    have c : x 1 ≠ x 2 := hxi.ne (by decide)
    have d : x 3 ≠ x 4 := hxi.ne (by decide)
    have e : x 3 ≠ x 5 := hxi.ne (by decide)
    have f : x 4 ≠ x 5 := hxi.ne (by decide)
    have ha : A∈triples n := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [A,Finset.card_insert_of_notMem,a,b,c]⟩
    have hb : B∈triples n := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [B,Finset.card_insert_of_notMem,d,e,f]⟩
    exact Finset.mem_biUnion.mpr ⟨actualRadiusSq p A,Finset.mem_image.mpr ⟨A,ha,rfl⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha,rfl⟩,Finset.mem_filter.mpr ⟨hb,hxr.symm⟩⟩⟩
  refine hA.trans (Finset.card_biUnion_le.trans_eq ?_)
  simp [pow_two]

theorem radii_heavy_actual (p : Fin n → Point) (hn : 0<n)
    (inj : Function.Injective p)
    (g : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3)
    {κ : ℝ} (hκ : 0≤κ)
    (hE : κ*(n:ℝ)^5 ≤ (disjointCollisionPairs p).card) :
      (κ/8)*(n:ℝ) ≤ ((heavy (radii p) (fun r => ((triplesOf p r).card:ℝ)) (κ/2) n).card:ℝ) := by
  classical
  let Z := radii p
  let m r := ((triplesOf p r).card:ℝ)
  let H := heavy Z m (κ/2) n
  let L := Z \ H
  have hHZ : H ⊆ Z := Finset.filter_subset _ _
  have hL := (hHZ : H ⊆ Z)
  have hE' : κ*(n:ℝ)^5≤∑ r ∈ Z,(m r)^2 := by
    apply hE.trans
    dsimp [Z,m]; exact_mod_cast energy_squared_counts p
  have hM : (∑ r ∈ Z,m r)≤(n:ℝ)^3 := by
    dsimp [Z,m]; exact_mod_cast (exact_mass p).le.trans (triple_card_le n)
  have hl : (∑ r ∈ L,(m r)^2)≤ (κ/2)*(n:ℝ)^5 := by
    calc
      _ ≤ ∑ r ∈ L, (κ/2*(n:ℝ)^2)*m r := by
        apply Finset.sum_le_sum
        intro r hr
        have ht : ¬κ/2*(n:ℝ)^2≤m r := fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1,h⟩)
        exact (pow_two (m r)).symm ▸ mul_le_mul_of_nonneg_right (le_of_not_ge ht) (Nat.cast_nonneg _)
      _ ≤ (κ/2)*(n:ℝ)^5 := by
        rw [←Finset.mul_sum]
        have hp := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s:=Z) (t:=H))
          (fun r _ _ => show 0≤m r from Nat.cast_nonneg _)).trans hM
        calc
          _ ≤ (κ/2*(n:ℝ)^2)*(n:ℝ)^3 := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by ring
  have hh : (∑ r ∈ H,(m r)^2)≤(H.card:ℝ)*(4*(n:ℝ)^4) := by
    calc
      _ ≤ ∑ _r ∈ H, 4*(n:ℝ)^4 := by
        apply Finset.sum_le_sum
        intro r _
        have hm : m r≤2*(n:ℝ)^2 := by dsimp [m]; exact_mod_cast multiplicity_bound_by_pairs p r hn inj g noFour
        have h := pow_le_pow_left₀ (show 0≤m r from Nat.cast_nonneg _) hm 2
        exact h.trans_eq (by ring)
      _ = _ := by simp
  have hsplit := Finset.sum_union (Finset.disjoint_sdiff.symm : Disjoint L H) (f:=fun r => (m r)^2)
  rw [Finset.sdiff_union_of_subset hHZ] at hsplit
  have hé := hE'.trans (hsplit.trans_le (add_le_add hl hh))
  apply le_of_mul_le_mul_right _ (show 0<4*(n:ℝ)^4 by positivity)
  change κ/8*(n:ℝ)*(4*(n:ℝ)^4) ≤ (H.card:ℝ)*(4*(n:ℝ)^4)
  nlinarith only [hé]

#print axioms multiplicity_bound_by_pairs
#print axioms radii_heavy_actual
end
end OSP.Erdos827
