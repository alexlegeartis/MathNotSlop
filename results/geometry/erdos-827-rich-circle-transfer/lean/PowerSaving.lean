import RadiusEnergy

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

theorem valid_from_456 (p : Fin n → Point) (I : Finset (Fin n))
    (h : ∀ S∈smallEdges p 4 ∪ smallEdges p 5 ∪ sixEdges p, ¬S ⊆ I) :
    RadiusDistinct p I := by
  intro A B ha hb hne hAI hBI he
  have hU := Finset.union_subset hAI hBI
  have hcap := Finset.card_union_add_card_inter A B
  have hlt : 3<(A∪B).card := by
    by_contra! hh
    have e := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁:=A) (s₂:=B))
      (show (A∪B).card≤A.card by omega)
    have f := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁:=A) (s₂:=B))
      (show (A∪B).card≤B.card by omega)
    exact hne (e.trans f.symm)
  obtain j|j|j : (A∪B).card=4 ∨ (A∪B).card=5 ∨ (A∪B).card=6 := by omega
  · have hh := mem_smallEdges_of_pair p A B ha hb hne j he
    exact h _ (by simp [hh]) hU
  · have hh := mem_smallEdges_of_pair p A B ha hb hne j he
    exact h _ (by simp [hh]) hU
  · have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    exact h _ (by simp [mem_sixEdges_of_disjoint_pair p A B ha hb hd he]) hU

theorem power_budget {N U M : ℝ} (hn : 1≤N) (hU : 0<U) (hm : 0≤M)
    (h3 : M^3≤N) (h4 : M^4≤N) (h5 : M^5≤N^3/U) :
    let q := M/(8*N)
    M/16≤N*q-(32*N^3*q^4+200*N^4*q^5+U*N^3*q^6) := by
  dsimp
  have N0 : 0<N := by linarith
  have hmn : 0≤M/(8*N) := by positivity
  let q : ℝ := M/(8*N)
  change M/16≤N*q-(32*N^3*q^4+200*N^4*q^5+U*N^3*q^6)
  have nq : N*q=M/8 := by
    dsimp [q]; field_simp
  have b3 : N^2*q^3 ≤ 1/8^3 := by
    dsimp [q]
    rw [div_pow,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<(8*N)^3)).2
    nlinarith only [mul_le_mul_of_nonneg_left h3 (show 0≤N^2 by positivity)]
  have b4 : N^3*q^4 ≤ 1/8^4 := by
    dsimp [q]
    rw [div_pow,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<(8*N)^4)).2
    nlinarith only [mul_le_mul_of_nonneg_left h4 (show 0≤N^3 by positivity)]
  have b5 : U*N^2*q^5 ≤ 1/8^5 := by
    dsimp [q]
    rw [div_pow,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<(8*N)^5)).2
    have h := (le_div_iff₀ hU).mp h5
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤N^2 by positivity)]
  have eq : 32*N^3*q^4+200*N^4*q^5+U*N^3*q^6 =
      (N*q)*(32*(N^2*q^3)+200*(N^3*q^4)+(U*N^2*q^5)) := by ring
  have sb : 32*(N^2*q^3)+200*(N^3*q^4)+(U*N^2*q^5)≤1/2 := by
    norm_num at b3 b4 b5 ⊢
    linarith only [b3,b4,b5]
  rw [eq,nq]
  have hp := mul_le_mul_of_nonneg_left sb (by positivity : 0≤M/8)
  linarith only [hp]

theorem power_saving (p : Fin n → Point) (hn : 0<n) (u : ℕ) (hu : 0<u)
    (inj : Function.Injective p)
    (g : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3)
    (mult : ∀ r, (triplesOf p r).card≤u) :
    ∃ I : Finset (Fin n), RadiusDistinct p I ∧
      min ((n:ℝ)^((1:ℝ)/4)) (((n:ℝ)^3/u)^((1:ℝ)/5))/16≤(I.card:ℝ) := by
  let N := (n:ℝ)
  let M := min (N^((1:ℝ)/4)) ((N^3/u)^((1:ℝ)/5))
  let q := M/(8*N)
  let bad := smallEdges p 4 ∪ smallEdges p 5 ∪ sixEdges p
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have hu0 : 0<(u:ℝ) := by exact_mod_cast hu
  have hA : 0≤N^((1:ℝ)/4) := Real.rpow_nonneg hN0.le _
  have hM : 0≤M := le_min hA (by positivity)
  have hM4 : M^4≤N := (pow_le_pow_left₀ hM (min_le_left _ _) _).trans_eq (by
    rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]; norm_num)
  have hM5 : M^5≤N^3/u := (pow_le_pow_left₀ hM (min_le_right _ _) _).trans_eq (root5_pow (by positivity))
  have hM3 : M^3≤N := by
    by_cases h : 1≤M
    · exact (pow_le_pow_right₀ h (by decide : (3:ℕ)≤4)).trans hM4
    · exact (pow_le_one₀ hM (le_of_not_ge h)).trans hN
  have hq0 : 0≤q := div_nonneg hM (by positivity)
  have hq1 : q≤1 := by
    apply (div_le_one (by positivity)).2
    have hmN : M≤N := by
      by_cases h : 1≤M
      · have hM14 : M ^ (1:ℕ) ≤ M^4 := pow_le_pow_right₀ h (by decide)
        rw [pow_one] at hM14
        exact hM14.trans hM4
      · exact (le_of_not_ge h).trans hN
    linarith only [hmN,hN]
  have h4 : ((smallEdges p 4).card:ℝ)≤32*N^3 := by
    have hh := smallEdges_count hn p inj g noFour (d:=4)
    norm_num [Nat.choose,←Nat.mul_assoc] at hh
    dsimp [N]; exact_mod_cast hh
  have h5 : ((smallEdges p 5).card:ℝ)≤200*N^4 := by
    have hh := smallEdges_count hn p inj g noFour (d:=5)
    norm_num [Nat.choose,←Nat.mul_assoc] at hh
    dsimp [N]; exact_mod_cast hh
  have h6 : ((sixEdges p).card:ℝ)≤(u:ℝ)*N^3 := by
    dsimp [N]; exact_mod_cast (energy_majorizes_six_edges p).trans (energy_le_multiplicity p u mult)
  have hmass : mass q bad ≤ 32*N^3*q^4+200*N^4*q^5+(u:ℝ)*N^3*q^6 := by
    have h := (mass_union q hq0 (smallEdges p 4 ∪ smallEdges p 5) (sixEdges p)).trans
      (add_le_add_left (mass_union q hq0 (smallEdges p 4) (smallEdges p 5)) _)
    rw [mass_uniform _ _ _ (small_uniform p),mass_uniform _ _ _ (small_uniform p),
      mass_uniform _ _ _ (sixEdges_card p)] at h
    exact h.trans (by gcongr)
  have hbudget := power_budget hN hu0 hM hM3 hM4 hM5
  have hb : ∀ S∈bad, (S : Finset (Fin n)).Nonempty := by
    intro S hS
    apply Finset.card_pos.mp
    obtain hS|hS := Finset.mem_union.mp hS
    · rcases Finset.mem_union.mp hS with k|k
      · rw [small_uniform p S k]; decide
      · rw [small_uniform p S k]; decide
    · rw [sixEdges_card p S hS]; decide
  obtain ⟨I,hI,hbad,_⟩ := one_score_thinning q 0 (M/16) hq0 hq1 (by norm_num)
    (by positivity) bad id (∅ : Edges (Fin n)) id hb (by
      have ht : M/16≤N*q-mass q bad := hbudget.trans (by gcongr)
      simpa only [Fintype.card_fin,id_eq,zero_mul,sub_zero,mass] using ht)
  exact ⟨I,valid_from_456 p I hbad,hI⟩

#print axioms power_saving
end
end OSP.Erdos827
