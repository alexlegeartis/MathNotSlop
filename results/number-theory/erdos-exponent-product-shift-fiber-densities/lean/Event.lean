import LocalBounds

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

def event (S : Finset ℕ) (L r : ℕ→ℕ) (m : ℕ) : Prop :=
  ∀ p∈S, m ≡ r p [MOD p^L p]

noncomputable def eventMass (S : Finset ℕ) (L : ℕ→ℕ) : ℝ :=
  ∏ p∈S, 1/(p:ℝ)^L p

def eventPeriod (S : Finset ℕ) (L : ℕ→ℕ) : ℕ :=
  ∏ p∈S, p^L p

theorem eventMass_pos (S : Finset ℕ) (L : ℕ→ℕ) (hp : ∀ p∈S,p.Prime) :
    0<eventMass S L := by
  unfold eventMass
  exact Finset.prod_pos fun p hp' => one_div_pos.mpr (pow_pos (by exact_mod_cast (hp p hp').pos) _)

theorem eventPeriod_pos (S : Finset ℕ) (L : ℕ→ℕ) (hp : ∀ p∈S,p.Prime) :
    0<eventPeriod S L := by
  unfold eventPeriod
  exact Finset.prod_pos fun p hp' => pow_pos (hp p hp').pos _

theorem event_period (S : Finset ℕ) (L r : ℕ→ℕ) :
    ∀ m, event S L r (m+eventPeriod S L) ↔ event S L r m := by
  intro m
  unfold event
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hd : p^L p∣eventPeriod S L := Finset.dvd_prod_of_mem _ hp
  obtain ⟨c,hc⟩ := hd
  rw [hc,Nat.mul_comm _ c,Nat.add_mul_modulus_modEq_iff]

theorem event_density (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime) :
    HasDensity (event S L r) (eventMass S L) := by
  have hh := residues_density (fun p:S => p.val) (fun p:S=>L p) (fun p:S=>r p)
    (fun p=>hp p p.property) Subtype.val_injective
  have he : mass (fun p:S=>p.val) (fun p:S=>L p) = eventMass S L := Finset.prod_coe_sort (s:=S) (f:=fun p:ℕ => 1/(p:ℝ)^L p)
  rw [he] at hh
  exact density_congr hh (fun m => by unfold residues event; exact ⟨fun h p hp=>h ⟨p,hp⟩,fun h p=>h p p.property⟩)

def extLen (S : Finset ℕ) (L : ℕ→ℕ) (p : ℕ) : ℕ := if p∈S then L p else 0

theorem enlarge_event {S T : Finset ℕ} (hST : S⊆T) (L r : ℕ→ℕ) (m : ℕ) :
    event S L r m ↔ residues (fun p:T => p.val) (fun p:T=>extLen S L p) (fun p:T=>r p) m := by
  unfold event residues extLen
  constructor
  · intro hm p
    by_cases h : p.val∈S
    · simpa [h] using hm p.val h
    · simp [h,Nat.modEq_one]
  · intro hm p hp
    simpa [hp] using hm ⟨p,hST hp⟩

theorem enlarge_mass {S T : Finset ℕ} (hST : S⊆T) (L : ℕ→ℕ) :
    mass (fun p:T=>p.val) (fun p:T=>extLen S L p) = eventMass S L := by
  unfold mass
  rw [Finset.prod_coe_sort (s:=T) (f:=fun p:ℕ => 1/(p:ℝ)^extLen S L p)]
  calc
    _ = ∏ p∈S, 1/(p:ℝ)^extLen S L p := by
      symm
      exact Finset.prod_subset hST (fun p hp hnot => by simp [extLen,hnot])
    _ = _ := by
      unfold eventMass
      exact Finset.prod_congr rfl fun p hp => by simp [extLen,hp]

theorem append_event_density {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hnot : p∉S)
    (hS : ∀ q∈S,q.Prime) (L r : ℕ→ℕ) (a k : ℕ) :
    HasDensity (fun m => event S L r m ∧ m ≡ k [MOD p^a]) (eventMass S L/(p:ℝ)^a) := by
  let L' := fun q:ℕ => if q=p then a else L q
  let r' := fun q:ℕ => if q=p then k else r q
  have hh := event_density (insert p S) L' r' (by intro q hq; obtain rfl|h := Finset.mem_insert.mp hq; exact hp; exact hS q h)
  have he : eventMass (insert p S) L' = eventMass S L/(p:ℝ)^a := by
    unfold eventMass
    rw [Finset.prod_insert hnot]
    have hprod : ∏ q∈S, 1/(q:ℝ)^L' q = ∏ q∈S, 1/(q:ℝ)^L q := by
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q≠p := by rintro rfl; exact hnot hq
      simp [L',hne]
    rw [hprod]
    simp [L',div_eq_mul_inv,mul_comm]
  rw [he] at hh
  apply density_congr hh
  intro m
  unfold event
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro q hq
      have hne : q≠p := by rintro rfl; exact hnot hq
      simpa [L',r',hne] using h q (Finset.mem_insert_of_mem hq)
    · simpa [L',r'] using h p (Finset.mem_insert_self _ _)
  · intro h q hq
    by_cases hqp : q=p
    · simpa [hqp,L',r'] using h.2
    · simpa [L',r',hqp] using h.1 q ((Finset.mem_insert.mp hq).resolve_left hqp)

theorem event_match_density (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime) (k : ℕ) :
    ∃ b, HasDensity (fun m => event S L r m ∧ isMatch m k) b := by
  obtain ⟨b,hb⟩ := finite_pattern_density k (event S L r) (eventPeriod S L)
    (eventPeriod_pos S L hp) (event_period S L r) {T|k∈T}
  refine ⟨b,density_congr hb ?_⟩
  intro m
  simp [mem_offsets]

noncomputable def gamma (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime) (k : ℕ) : ℝ :=
  Classical.choose (event_match_density S L r hp k)

theorem gamma_density (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime) (k : ℕ) :
    HasDensity (fun m => event S L r m ∧ isMatch m k) (gamma S L r hp k) :=
  Classical.choose_spec (event_match_density S L r hp k)

theorem vcap_eq_cap {P B k m s : ℕ} (h : k<m) :
    vcap s (fun p : primeSet P => p.val) B k m = cap s P B (m-k) := by
  unfold vcap cap W
  apply Finset.prod_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro a ha
  have he : m ≡ k [MOD p.val^(a:ℕ)] ↔ p.val^(a:ℕ) ∣ m-k :=
    ⟨fun h => h.symm.dvd', fun h' => (Nat.modEq_of_dvd' h.le h').symm⟩
  simp only [he]

theorem cap_choice_large (Pmin : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ P B : ℕ, Pmin≤P ∧ primeTail P+(P+1:ℝ)/(2:ℝ)^B≤ε := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp primeTail_vanish (ε/2) (by positivity)
  let P := max N Pmin
  have hP := hN P (le_max_left _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (primeTail_nonneg P)] at hP
  have hB0 : Tendsto (fun B:ℕ => (P+1:ℝ)/(2:ℝ)^B) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0≤(1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ)<1)).const_mul (P+1:ℝ)
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp hB0 (ε/2) (by positivity)
  have hh := hB B le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
  exact ⟨P,B,le_max_right _ _,by linarith⟩

theorem gamma_bound (S : Finset ℕ) (L r : ℕ→ℕ) (hp : ∀ p∈S,p.Prime)
    (k s : ℕ) (hk : 0<k) (U : ℝ)
    (hU : ∀ P B : ℕ, S⊆primeSet P →
      (∏ p∈primeSet P, localMean s p (extLen S L p) (r p) k B) ≤ U) :
    gamma S L r hp k ≤ eventMass S L * U/(k:ℝ)^s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  classical
  obtain ⟨P,B,hP,hPB⟩ := cap_choice_large (S.sup id) hε
  have hSP : S⊆primeSet P := by
    intro p hp'
    exact mem_primeSet.mpr ⟨(Finset.le_sup (f:=id) hp').trans hP,hp p hp'⟩
  let A (m : ℕ) := ind (event S L r m)*vcap s (fun p : primeSet P => p.val) B k m/(k:ℝ)^s
  have hA0 (m : ℕ) : 0≤A m := div_nonneg (mul_nonneg (ind_nonneg _) (vcap_nonneg _ _ _ _ _)) (by positivity)
  have hf : ∀ X, freq X (fun m=>event S L r m ∧ isMatch m k) ≤ avg X A + ε := by
    intro X
    have he : freq X (fun m=>event S L r m ∧ isMatch m k) ≤
        avg X A + freq X (fun m => capBad P B m k) := by
      unfold freq
      rw [← avg_add]
      apply avg_mono
      intro m hm hmX
      by_cases hgood : event S L r m ∧ isMatch m k
      · rw [ind_eq_one hgood]
        by_cases hbad : capBad P B m k
        · rw [ind_eq_one hbad]
          linarith [hA0 m]
        · unfold A
          rw [ind_eq_one hgood.1,one_mul]
          have ⟨hk0,hkm,heq⟩ := hgood.2
          have hbig (p : ℕ) (hpp : p.Prime) (h : P<p) : ¬p^2∣m-k :=
            fun hd => hbad ⟨hkm,Or.inl ⟨p,hpp,h,hd⟩⟩
          have hsmall (p : ℕ) (hpp : p∈primeSet P) : ¬p^B∣m-k :=
            fun hd => hbad ⟨hkm,Or.inr ⟨p,hpp,hd⟩⟩
          rw [vcap_eq_cap hkm,cap_eq (by omega : 0<m-k) hbig hsmall,heq,
            div_self (pow_ne_zero _ (by positivity : (k:ℝ)≠0)), ind_eq_zero hbad,add_zero]
      · rw [ind_eq_zero hgood]
        exact add_nonneg (hA0 m) (ind_nonneg _)
    have hb : freq X (fun m=>capBad P B m k) ≤ ε := (bad_cap_bound X k P B).trans hPB
    linarith
  have hmean := conditioned_vcap_mean s (fun p:primeSet P=>p.val) (fun p=>extLen S L p.val)
    (fun p=>r p.val) (fun p=>(mem_primeSet.mp p.property).2) Subtype.val_injective B k
  rw [enlarge_mass hSP] at hmean
  have hmean' : Tendsto (fun X => avg X A) atTop
      (𝓝 (eventMass S L*(∏ p∈primeSet P, localMean s p (extLen S L p) (r p) k B)/(k:ℝ)^s)) := by
    have he (m : ℕ) : A m = ind (residues (fun p:primeSet P=>p.val)
        (fun p=>extLen S L p.val) (fun p=>r p.val) m)*vcap s (fun p:primeSet P=>p.val) B k m/(k:ℝ)^s := by
      unfold A
      rw [propext (enlarge_event hSP L r m)]
    have havg (X : ℕ) : avg X A = avg X (fun m=>ind (residues (fun p:primeSet P=>p.val)
        (fun p=>extLen S L p.val) (fun p=>r p.val) m)*vcap s (fun p:primeSet P=>p.val) B k m)/(k:ℝ)^s := by
      unfold avg
      simp_rw [he]
      rw [← Finset.sum_div]
      ring
    simp_rw [havg]
    change Tendsto _ _ (𝓝 (eventMass S L * (∏ p ∈ primeSet P, localMean s p (extLen S L p) (r p) k B)/(k:ℝ)^s))
    have ht := hmean.div_const ((k:ℝ)^s)
    change Tendsto _ _ (𝓝 (eventMass S L * (∏ p : primeSet P, localMean s p.val (extLen S L p.val) (r p.val) k B)/(k:ℝ)^s)) at ht
    rw [Finset.prod_coe_sort (s:=primeSet P) (f:=fun p:ℕ=>localMean s p (extLen S L p) (r p) k B)] at ht
    exact ht
  have hg := le_of_tendsto_of_tendsto' (gamma_density S L r hp k) (hmean'.add_const ε) hf
  have hU' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hU P B hSP)
    (eventMass_pos S L hp).le) (show 0≤(k:ℝ)^s by positivity)
  linarith

#print axioms event_density
#print axioms gamma_bound
end ErdosShift
