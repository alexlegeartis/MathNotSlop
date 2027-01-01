import Geometry

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
namespace Covariogram
noncomputable section

def evenArea {d : ℕ} (a : Measure (E d)) := a + Measure.map (fun x=> -x) a

def normalSupport {d n : ℕ} {K : Body d} (P : PolyData K n) : Set (E d) :=
  range P.u ∪ range (fun i=> -P.u i)

/-- Established surface-area measure facts.  In particular the finite
support input does not impose any orientation on the recovered facets:
it simply says the body is polyhedral. -/
structure AreaTheory (d : ℕ) where
  area : Body d→Measure (E d)
  finite : ∀ K,area K univ ≠ ∞
  poly_atoms : ∀ {K : Body d} {n : ℕ} (P : PolyData K n),
    (∀ i,0<area K {P.u i}) ∧
    area K (range P.u)ᶜ=0
  finite_poly : ∀ K (S : Set (E d)), S.Finite → area K Sᶜ=0 →
    ∃ (n : ℕ) (Q : PolyData K n),∀ i,Q.u i∈S
  brightness : Body d→E d→ℝ
  directional : ∀ K u,‖u‖=1→
    HasDerivWithinAt (fun t : ℝ=>covar K (t•u)) (-brightness K u) (Set.Ici 0) 0
  even_from_brightness : ∀ K H,(∀ u : E d,‖u‖=1→brightness K u=brightness H u)→
    evenArea (area K)=evenArea (area H)
  minkowski : ∀ K H,area K=area H→∃ a : E d,carrier H=transSet (carrier K) a
  minkowski_neg : ∀ K H,area H=Measure.map (fun x=> -x) (area K) →
    ∃ a : E d,carrier H=transSet (pointOpp (carrier K)) a

/-- Cauchy's projection formula and uniqueness of the even cosine
    transform are used through even_from_brightness, not an already
    combined covariogram theorem. -/
theorem AreaTheory.even_from_germ {d : ℕ} (T : AreaTheory d) (K H : Body d)
    (h : Germ K H) : evenArea (T.area K)=evenArea (T.area H) := by
  apply T.even_from_brightness
  intro u hu
  exact neg_injective (germ_derivative_unique h u _ _ (T.directional K u hu) (T.directional H u hu))

theorem atom_zero {d n : ℕ} (T : AreaTheory d) {K : Body d} (P : PolyData K n)
    (x : E d) (hx : x∉range P.u) : T.area K {x}=0 := by
  apply le_antisymm _ zero_le
  rw [← (T.poly_atoms P).2]
  apply measure_mono
  intro y hy
  simpa [(mem_singleton_iff.mp hy)] using hx

theorem even_atom {d : ℕ} (μ : Measure (E d)) (x : E d) :
    evenArea μ {x}=μ {x}+μ {-x} := by
  have hm : Measurable (fun x : E d => -x) := continuous_neg.measurable
  simp only [evenArea,Measure.add_apply,Measure.map_apply hm (measurableSet_singleton x)]
  have hpre : (fun y : E d=> -y) ⁻¹' {x} = {-x} := by
    ext y
    simp only [mem_preimage,mem_singleton_iff,neg_eq_iff_eq_neg]
  rw [hpre]

/-- Two measures concentrated on a common finite set coincide once their
    singleton masses coincide. No prior extensionality hypothesis. -/
theorem finite_atomic_ext {d : ℕ} (μ ν : Measure (E d)) (S : Set (E d)) (hs : S.Finite)
    (hμ : μ Sᶜ=0) (hν : ν Sᶜ=0) (ha : ∀ x, μ {x}=ν {x}) : μ=ν := by
  classical
  have hh : ∀ F : Finset (E d),μ (↑F : Set (E d))=ν (↑F : Set (E d)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F haF ih =>
      have hd : Disjoint {a} (↑F : Set (E d)) := by simpa [Set.disjoint_singleton_left] using haF
      have hm : MeasurableSet (↑F : Set (E d)) := F.finite_toSet.measurableSet
      rw [Finset.coe_insert,← Set.singleton_union,measure_union hd hm,measure_union hd hm,ha,ih]
  apply Measure.ext
  intro t ht
  have htS : (t∩S).Finite := hs.subset inter_subset_right
  have h' := hh htS.toFinset
  rw [Set.Finite.coe_toFinset,measure_inter_conull hμ,measure_inter_conull hν] at h'
  exact h'

theorem poly_ext_atoms {d n m : ℕ} (T : AreaTheory d) {K H : Body d}
    (P : PolyData K n) (Q : PolyData H m) (ha : ∀ v,T.area K {v}=T.area H {v}) :
    T.area K=T.area H := by
  let S := range P.u ∪ range Q.u
  have hf : S.Finite := (finite_range _).union (finite_range _)
  have hP : T.area K Sᶜ=0 := by
    apply measure_mono_null _ (T.poly_atoms P).2
    exact compl_subset_compl.mpr subset_union_left
  have hQ : T.area H Sᶜ=0 := by
    apply measure_mono_null _ (T.poly_atoms Q).2
    exact compl_subset_compl.mpr subset_union_right
  exact finite_atomic_ext _ _ S hf hP hQ ha

theorem poly_ext_atoms_neg {d n m : ℕ} (T : AreaTheory d) {K H : Body d}
    (P : PolyData K n) (Q : PolyData H m) (ha : ∀ v,T.area H {v}=T.area K {-v}) :
    T.area H=Measure.map (fun x=> -x) (T.area K) := by
  let S := range Q.u ∪ range (fun i=> -P.u i)
  have hf : S.Finite := (finite_range _).union (finite_range _)
  have hQ : T.area H Sᶜ=0 := by
    apply measure_mono_null _ (T.poly_atoms Q).2
    exact compl_subset_compl.mpr subset_union_left
  have hP : Measure.map (fun x=> -x) (T.area K) Sᶜ=0 := by
    rw [Measure.map_apply continuous_neg.measurable hf.measurableSet.compl]
    apply measure_mono_null _ (T.poly_atoms P).2
    intro x hx h'
    obtain ⟨i,rfl⟩ := h'
    exact hx (Or.inr ⟨i,rfl⟩)
  apply finite_atomic_ext _ _ S hf hQ hP
  intro v
  rw [Measure.map_apply continuous_neg.measurable (measurableSet_singleton v),ha]
  have hpre : (fun y : E d=> -y) ⁻¹' {v} = {-v} := by
    ext y
    simp only [mem_preimage,mem_singleton_iff,neg_eq_iff_eq_neg]
  rw [hpre]

theorem even_support {d n : ℕ} (T : AreaTheory d) {K : Body d} (P : PolyData K n) :
    evenArea (T.area K) (normalSupport P)ᶜ=0 := by
  have hs : (normalSupport P)ᶜ ⊆ (range P.u)ᶜ := by
    intro x hx h'
    exact hx (Or.inl h')
  have hs' : (fun x : E d=> -x) ⁻¹' (normalSupport P)ᶜ ⊆ (range P.u)ᶜ := by
    intro x hx h'
    obtain ⟨i,rfl⟩ := h'
    exact hx (Or.inr ⟨i,rfl⟩)
  have hc : MeasurableSet (normalSupport P)ᶜ :=
    ((finite_range P.u).union (finite_range (fun i=> -P.u i))).measurableSet.compl
  rw [evenArea,Measure.add_apply,Measure.map_apply continuous_neg.measurable hc]
  have h1 := (measure_mono (μ:=T.area K) hs).trans_eq (T.poly_atoms P).2
  have h2 := (measure_mono (μ:=T.area K) hs').trans_eq (T.poly_atoms P).2
  exact add_eq_zero.mpr ⟨le_antisymm h1 bot_le,le_antisymm h2 bot_le⟩

theorem competitor_poly {d n : ℕ} (T : AreaTheory d) {K H : Body d}
    (P : PolyData K n) (hg : Germ K H) :
    ∃ (m : ℕ) (Q : PolyData H m),∀ p,Q.u p∈normalSupport P := by
  have h := T.even_from_germ K H hg
  have h0 := even_support T P
  rw [h] at h0
  have ha : T.area H (normalSupport P)ᶜ=0 := by
    rw [evenArea,Measure.add_apply] at h0
    exact (add_eq_zero.mp h0).1
  exact T.finite_poly H (normalSupport P) ((finite_range _).union (finite_range _)) ha

theorem sign_index {d n m : ℕ} {K H : Body d} (P : PolyData K n) (Q : PolyData H m)
    (h : ∀ p,Q.u p∈normalSupport P) :
    ∃ (idx : Fin m→Fin n) (s : Fin m→ℝ), (∀ p,s p=1∨s p= -1) ∧
      ∀ p,Q.u p=s p•P.u (idx p) := by
  classical
  have hh (p : Fin m) : ∃ i : Fin n,∃ s : ℝ,(s=1∨s= -1)∧Q.u p=s•P.u i := by
    rcases h p with h'|h'
    · obtain ⟨i,hi⟩ := h'
      exact ⟨i,1,Or.inl rfl,by simpa using hi.symm⟩
    · obtain ⟨i,hi⟩ := h'
      exact ⟨i,-1,Or.inr rfl,by simpa using hi.symm⟩
  choose idx s hsg using hh
  exact ⟨idx,s,fun p=>(hsg p).1,fun p=>(hsg p).2⟩

theorem nonanti {d n : ℕ} {K : Body d} (P : PolyData K n)
    (hp : PairSeparate (forms P.u)) :
    ∀ i j,P.u i≠ -P.u j := by
  intro i j h
  by_cases e : i=j
  · subst j
    have hh := congrArg (fun x : E d=>x+P.u i) h
    simp at hh
    have h0 : P.u i=0 := by
      have hh' : (2:ℝ)•P.u i=0 := by simpa [two_smul] using hh
      exact (smul_eq_zero.mp hh').resolve_left (by norm_num)
    simpa [h0] using P.unit i
  · obtain ⟨x,hx,hx'⟩ := hp.2 i j e
    simp only [forms_apply,h,inner_neg_left,neg_eq_zero] at hx
    exact hx' hx

/-- All competitor facets have one common orientation. For any direction
their positive or negative partner is absent; the pair-mass identity then
recovers the area measure, including points outside the finite support. -/
theorem oriented_area {d n m : ℕ} (T : AreaTheory d) {K H : Body d}
    (P : PolyData K n) (Q : PolyData H m) (pair : PairSeparate (forms P.u))
    (h : evenArea (T.area K)=evenArea (T.area H))
    (s : ℝ) (hs : s=1∨s= -1) (idx : Fin m→Fin n)
    (hn : ∀ p,Q.u p=s•P.u (idx p)) : Congruent K H := by
  have hp (v : E d) : T.area K {v}+T.area K {-v}=T.area H {v}+T.area H {-v} := by
    have hh := congrArg (fun μ : Measure (E d)=> μ {v}) h
    simpa only [even_atom] using hh
  have hnon := nonanti P pair
  rcases hs with hs|hs
  · have hQ (p : Fin m) : Q.u p=P.u (idx p) := by simp [hn,hs]
    have he (v : E d) : T.area K {v}=T.area H {v} := by
      by_cases hv : v∈range P.u
      · obtain ⟨i,rfl⟩ := hv
        have hK0 : T.area K {-P.u i}=0 :=
          atom_zero T P _ (fun ⟨j,hj⟩=>hnon j i hj)
        have hH0 : T.area H {-P.u i}=0 :=
          atom_zero T Q _ (fun ⟨j,hj⟩=>hnon (idx j) i ((hQ j).symm.trans hj))
        simpa [hK0,hH0] using hp (P.u i)
      · rw [atom_zero T P _ hv,atom_zero T Q _ (fun ⟨j,hj⟩=>hv ⟨idx j,(hQ j).symm.trans hj⟩)]
    obtain ⟨a,ha⟩ := T.minkowski K H (poly_ext_atoms T P Q he)
    exact ⟨a,Or.inl ha⟩
  · have hQ (p : Fin m) : Q.u p= -P.u (idx p) := by simp [hn,hs]
    have he (v : E d) : T.area H {v}=T.area K {-v} := by
      by_cases hv : -v∈range P.u
      · obtain ⟨i,hi⟩ := hv
        have hK0 : T.area K {v}=0 := atom_zero T P _ (fun ⟨j,hj⟩=>
          hnon j i (hj.trans (by rw [hi]; simp)))
        have hH0 : T.area H {-v}=0 := atom_zero T Q _ (fun ⟨j,hj⟩=>
          hnon i (idx j) (hi.trans (hj.symm.trans (hQ j))))
        simpa [hK0,hH0] using (hp v).symm
      · have hQ0 : v∉range Q.u := by
          rintro ⟨j,hj⟩
          apply hv
          refine ⟨idx j,?_⟩
          rw [← hj,hQ,neg_neg]
        rw [atom_zero T Q _ hQ0,atom_zero T P _ hv]
    obtain ⟨a,ha⟩ := T.minkowski_neg K H (poly_ext_atoms_neg T P Q he)
    exact ⟨a,Or.inr ha⟩

/-- Original polyhedral uniqueness step.  Classical inputs: area measure,
volume Hessian, and connectivity of the ridge graph of a polytope. -/
theorem good_rigid {d : ℕ} (T : AreaTheory d)
    (hessian : ∀ {K : Body d} {n : ℕ} (P : PolyData K n),Nonempty (HessianData P))
    (connected : ∀ {K : Body d} {n : ℕ} (P : PolyData K n) (i j : Fin n),
      Relation.ReflTransGen (Ridge P) i j)
    (hnonempty : ∀ {K : Body d} {n : ℕ} (P : PolyData K n),0<n)
    {K H : Body d} (good : Good K) (hg : Germ K H) : Congruent K H := by
  obtain ⟨n,P,pair,triple,acute⟩ := good
  obtain ⟨m,Q,hQ⟩ := competitor_poly T P hg
  obtain ⟨idx,s,hs,hn⟩ := sign_index P Q hQ
  obtain ⟨HP⟩ := hessian P
  obtain ⟨HQ⟩ := hessian Q
  have he : ∀ p q,p≠q→idx p=idx q→HQ.M p q=0 := by
    intro p q hpq hidx
    apply HQ.parallel_zero p q hpq
    rw [hn p,hn q,hidx]
    rcases hs p with h|h <;> rcases hs q with h'|h' <;> simp [h,h']
  have hc : ∀ p x, (∑ q,HQ.M p q*⟪s q•P.u (idx q),x⟫)=0 := by
    intro p x
    simp_rw [← hn]
    exact HQ.kernel p x
  have hquad := germ_quadratic HP HQ hg
  rw [show Q.u=(fun p=>s p•P.u (idx p)) from funext hn] at hquad
  have hconn : ∀ p q, Relation.ReflTransGen (fun a b=>a≠b∧0<HQ.M a b) p q := by
    intro p q
    induction connected Q p q with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨h.1,(HQ.positive_iff _ _ h.1).2 h⟩
  have orient := orientation P.u P.unit pair triple idx s hs HP.M HQ.M HP.sym HQ.sym HQ.nonneg he
    (fun i j hij hp=>acute i j ((HP.positive_iff i j hij).1 hp)) HP.kernel hc hquad hconn
  let p₀ : Fin m := ⟨0,hnonempty Q⟩
  exact oriented_area T P Q pair (T.even_from_germ K H hg) (s p₀) (hs p₀) idx
    (fun p=>by rw [← orient p p₀]; exact hn p)
end
end Covariogram
