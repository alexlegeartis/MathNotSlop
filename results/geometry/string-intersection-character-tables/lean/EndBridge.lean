import EndTest
open Finset
namespace StringIP
variable {G : Type*} [Group G] {n : ℕ} {r : Fin n → G}
private lemma splitGen (hv : Inv r) (hs : IsString r)
    {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) {x : G} (hx : x ∈ gen r I) :
    ∃ u ∈ gen r (I.filter (· < i)), ∃ v ∈ gen r (I.filter (i < ·)), x = u*v := by
  let L := gen r (I.filter (· < i))
  let R := gen r (I.filter (i < ·))
  let P := fun z : G => ∃ u ∈ L, ∃ v ∈ R, z = u*v
  have step (z : G) (hz : P z) (j : Fin n) (hj : j ∈ I) : P (z*r j) := by
    obtain ⟨u,hu,v,hv',rfl⟩ := hz
    rcases lt_or_gt_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) with h|h
    · have hc : Commute (r j) v := by
        change v ∈ Subgroup.closure (r '' (↑(I.filter (i < ·)) : Set (Fin n))) at hv'
        induction hv' using Subgroup.closure_induction with
        | mem w hw =>
          obtain ⟨k,hk,rfl⟩ := hw
          have h' := (mem_filter.mp hk).2
          exact hs j k (by omega)
        | one => exact Commute.one_right _
        | mul a b _ _ ha hb => exact ha.mul_right hb
        | inv a _ ha => exact ha.inv_right
      refine ⟨u*r j,L.mul_mem hu (gen_mem (mem_filter.mpr ⟨hj,h⟩)),v,hv',?_⟩
      rw [mul_assoc,mul_assoc,hc.eq]
    · exact ⟨u,hu,v*r j,R.mul_mem hv' (gen_mem (mem_filter.mpr ⟨hj,h⟩)),mul_assoc ..⟩
  unfold gen at hx
  refine Subgroup.closure_induction_right (p:=fun z _ => P z)
    ⟨1,L.one_mem,1,R.one_mem,(one_mul _).symm⟩ ?_ ?_ hx
  · rintro z _ _ ⟨j,hj,rfl⟩ hz
    exact step z hz j hj
  · rintro z _ _ ⟨j,hj,rfl⟩ hz
    rw [show (r j)⁻¹ = r j from inv_eq_of_mul_eq_one_right (hv j).1]
    exact step z hz j hj

private lemma glueEnds {A B : Finset (Fin n)} (ha : IPon r A) (hb : IPon r B)
    (hab : gen r A ⊓ gen r B = gen r (A ∩ B))
    {I J : Finset (Fin n)} (hi : I ⊆ A) (hj : J ⊆ B) {x : G}
    (xi : x ∈ gen r I) (xj : x ∈ gen r J) : x ∈ gen r (I ∩ J) := by
  have xm : x ∈ gen r (A ∩ B) := hab ▸ (show x ∈ gen r A ⊓ gen r B from ⟨gen_mono hi xi,gen_mono hj xj⟩)
  have xu : x ∈ gen r (I ∩ (A ∩ B)) := by
    rw [← ha I _ hi inter_subset_left]; exact ⟨xi,xm⟩
  apply gen_mono (show (I ∩ (A ∩ B)) ∩ J ⊆ I ∩ J from inter_subset_inter inter_subset_left (Subset.refl _))
  rw [← hb _ J (Subset.trans inter_subset_right inter_subset_right) hj]
  exact ⟨xu,xj⟩

theorem end_internal (G : Type*) [Group G] : EndInput G := by
  intro m r hv hs K _ a b he ha hb hab I J hi hj
  have pair (S T : Finset (Fin m)) (s : S ⊆ K) (t : T ⊆ K)
      (i j : Fin m) (ik : i ∈ K) (jk : j ∈ K) (is' : i ∉ S) (jt : j ∉ T)
      (ij : i ≤ j) : gen r S ⊓ gen r T ≤ gen r (S ∩ T) := by
    let L := fun (D : Finset (Fin m)) (k : Fin m) => D.filter (· < k)
    let R := fun (D : Finset (Fin m)) (k : Fin m) => D.filter (k < ·)
    have left (D : Finset (Fin m)) (d : D ⊆ K) (k : Fin m) (hk : k ∈ K) : L D k ⊆ K.erase b := by
      intro l h
      obtain ⟨hl,hlk⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨(hlk.trans_le (he.2.2.2 k hk).2).ne,d hl⟩
    have right (D : Finset (Fin m)) (d : D ⊆ K) (k : Fin m) (hk : k ∈ K) : R D k ⊆ K.erase a := by
      intro l h
      obtain ⟨hl,hlk⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨((he.2.2.2 k hk).1.trans_lt hlk).ne',d hl⟩
    intro x hx
    obtain ⟨u,hu,v,hv',h⟩ := splitGen hv hs is' hx.1
    obtain ⟨w,hw,z,hz,h'⟩ := splitGen hv hs jt hx.2
    have e : u⁻¹*w = v*z⁻¹ := by
      have h0 := h.symm.trans h'
      calc
        _ = u⁻¹*(w*z)*z⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← h0]; simp [mul_assoc]
    let U := R S i ∪ R T j
    let V := L S i ∪ L T j
    have hd : u⁻¹*w ∈ gen r (U ∩ V) := by
      apply glueEnds ha hb hab (union_subset (right S s i ik) (right T t j jk))
        (union_subset (left S s i ik) (left T t j jk))
      · rw [e]
        exact (gen r U).mul_mem (gen_mono subset_union_left hv')
          ((gen r U).inv_mem (gen_mono subset_union_right hz))
      · exact (gen r V).mul_mem ((gen r V).inv_mem (gen_mono subset_union_left hu))
          (gen_mono subset_union_right hw)
    have sub : U ∩ V ⊆ R S i ∩ L T j := by
      intro k hk
      simp only [U,V,L,R,mem_inter,mem_union,mem_filter] at hk ⊢
      rcases hk with ⟨⟨h1,h2⟩|⟨h1,h2⟩,⟨h3,h4⟩|⟨h3,h4⟩⟩
      · omega
      · exact ⟨⟨h1,h2⟩,h3,h4⟩
      · omega
      · omega
    have dm := gen_mono sub hd
    have ut : u ∈ gen r (L T j) := by
      have h0 := (gen r (L T j)).mul_mem hw ((gen r (L T j)).inv_mem (gen_mono inter_subset_right dm))
      simpa [mul_assoc] using h0
    have vt : v ∈ gen r (R S i) := hv'
    have zs : z ∈ gen r (R S i) := by
      have h0 := (gen r (R S i)).mul_mem ((gen r (R S i)).inv_mem (gen_mono inter_subset_left dm)) vt
      rw [e] at h0
      simpa [mul_assoc] using h0
    have commonL : u ∈ gen r (L S i ∩ L T j) := by
      rw [← hb _ _ (left S s i ik) (left T t j jk)]; exact ⟨hu,ut⟩
    have commonR : z ∈ gen r (R S i ∩ R T j) := by
      rw [← ha _ _ (right S s i ik) (right T t j jk)]; exact ⟨zs,hz⟩
    have lift' {C D : Finset (Fin m)} (c : C ⊆ S) (d : D ⊆ T) :
        gen r (C ∩ D) ≤ gen r (S ∩ T) := gen_mono (inter_subset_inter c d)
    rw [h',show w = u*(u⁻¹*w) by simp]
    exact (gen r _).mul_mem ((gen r _).mul_mem
      (lift' (filter_subset _ _) (filter_subset _ _) commonL)
      (lift' (filter_subset _ _) (filter_subset _ _) dm))
      (lift' (filter_subset _ _) (filter_subset _ _) commonR)
  apply le_antisymm _ (le_inf (gen_mono inter_subset_left) (gen_mono inter_subset_right))
  by_cases h : K ⊆ I
  · rw [inter_eq_right.mpr (Subset.trans hj h)]; exact inf_le_right
  by_cases g : K ⊆ J
  · rw [inter_eq_left.mpr (Subset.trans hi g)]; exact inf_le_left
  obtain ⟨i,ik,ii⟩ := not_subset.mp h
  obtain ⟨j,jk,jj⟩ := not_subset.mp g
  rcases le_total i j with ij|ji
  · exact pair I J hi hj i j ik jk ii jj ij
  · rw [inf_comm,inter_comm]; exact pair J I hj hi j i jk ik jj ii ji
end StringIP
