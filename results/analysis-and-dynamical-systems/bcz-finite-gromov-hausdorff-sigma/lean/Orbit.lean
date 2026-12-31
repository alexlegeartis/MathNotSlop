import Strata
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Order.Lattice
noncomputable section
open Set Function Finset Polynomial
open scoped BigOperators Topology
namespace BCZ

def vecPoly {d:ℕ} (f:Fin d→ℝ) : Polynomial ℝ :=
  ∑ i:Fin d, Polynomial.monomial i.val (f i)

theorem vecPoly_coeff {d:ℕ} (f:Fin d→ℝ) (i:Fin d) : (vecPoly f).coeff i.val=f i := by
  unfold vecPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    rw [Polynomial.coeff_monomial]
    split
    · rename_i h; exfalso; exact hji (Fin.ext h)
    · rfl
  · simp

theorem vecPoly_inj {d:ℕ} : Injective (@vecPoly d) := by
  intro u v h
  funext i
  have H := congrArg (fun p:Polynomial ℝ=>p.coeff i.val) h
  simpa only [vecPoly_coeff] using H

theorem vecPoly_deg {d:ℕ} (f:Fin d→ℝ) : (vecPoly f).natDegree≤d := by
  unfold vecPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans i.isLt.le

theorem vecPoly_eval {d:ℕ} (f:Fin d→ℝ) (x:ℝ) :
    (vecPoly f).eval x=∑ i:Fin d,f i*x^i.val := by
  simp [vecPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

abbrev PairDim (n:ℕ) := Fintype.card (Fin (n+1)×Fin (n+1))
abbrev Perm (n:ℕ) := Equiv.Perm (Fin (n+1))
abbrev SampleCount (n:ℕ) := PairDim n * Fintype.card (Perm n×Perm n)+1

def pairIndex (n:ℕ) : (Fin (n+1)×Fin (n+1))≃Fin (PairDim n) := Fintype.equivFin _

def orbitVector {n m:ℕ} (u:ArrayType n m) (π:Perm n) : Fin (PairDim n)→ℝ :=
  fun i=>u.val (π ((pairIndex n).symm i).1) (π ((pairIndex n).symm i).2)

def orbitValue {n m:ℕ} (u:ArrayType n m) (π:Perm n) (x:ℝ) : ℝ :=
  (vecPoly (orbitVector u π)).eval x

def orbitMin {n m:ℕ} (u:ArrayType n m) (x:ℝ) : ℝ :=
  (univ:Finset (Perm n)).inf' univ_nonempty (fun π=>orbitValue u π x)

theorem orbitValue_continuous {n m:ℕ} (π:Perm n) (x:ℝ) :
    Continuous (fun u:ArrayType n m=>orbitValue u π x) := by
  simp only [orbitValue,vecPoly_eval]
  apply continuous_finsetSum
  intro i hi
  apply Continuous.mul_const
  have H1 : Continuous (fun u:ArrayType n m=>u.val (π ((pairIndex n).symm i).1)) := (continuous_apply _).comp continuous_subtype_val
  exact (continuous_apply _).comp H1

theorem orbitMin_continuous {n m:ℕ} (x:ℝ) :
    Continuous (fun u:ArrayType n m=>orbitMin u x) := by
  unfold orbitMin
  exact Continuous.finset_inf'_apply univ_nonempty (fun π _=>orbitValue_continuous π x)

theorem orbitMin_nonneg {n m:ℕ} (u:ArrayType n m) {x:ℝ} (hx:0≤x) :
    0≤orbitMin u x := by
  unfold orbitMin
  apply le_inf'
  intro π hπ
  rw [orbitValue,vecPoly_eval]
  exact sum_nonneg (fun i _=>mul_nonneg (u.property.2.2.2.1 _ _).1 (pow_nonneg hx _))

theorem orbitValue_transport {n m:ℕ} (u v:ArrayType n m) (e:Perm n)
    (he:∀ i j,v.val (e i) (e j)=u.val i j) (π:Perm n) (x:ℝ) :
    orbitValue u π x=orbitValue v (π.trans e) x := by
  unfold orbitValue orbitVector
  congr 1
  congr 1
  funext i
  exact (he _ _).symm

theorem orbitMin_equal {n m:ℕ} (u v:ArrayType n m) (h:arrayMap u=arrayMap v) (x:ℝ) :
    orbitMin u x=orbitMin v x := by
  obtain ⟨e,he⟩ := (mkGH_equiv_iff _ _ (array_sep u) (array_sep v)).mp h
  change (Perm n) at e
  have HE : ∀ i j,v.val (e i) (e j)=u.val i j := he
  suffices H : ∀ (u v:ArrayType n m) (e:Perm n), (∀ i j,v.val (e i) (e j)=u.val i j) → orbitMin u x≤orbitMin v x by
    exact le_antisymm (H u v e HE) (H v u e.symm (fun i j=>by
      have hh := HE (e.symm i) (e.symm j)
      simpa only [e.apply_symm_apply] using hh.symm))
  intro u v e he
  obtain ⟨π,hπ,hmin⟩ := Finset.exists_mem_eq_inf' (univ_nonempty : (univ:Finset (Perm n)).Nonempty) (fun π=>orbitValue v π x)
  have he' : ∀ i j,u.val (e.symm i) (e.symm j)=v.val i j := by
    intro i j
    have H := he (e.symm i) (e.symm j)
    simpa using H.symm
  have htran := orbitValue_transport v u e.symm he' π x
  unfold orbitMin
  rw [hmin,htran]
  exact Finset.inf'_le _ (mem_univ _)

theorem orbitPol_eq_implies {n m:ℕ} (u v:ArrayType n m) (π σ:Perm n)
    (h:vecPoly (orbitVector u π)=vecPoly (orbitVector v σ)) : arrayMap u=arrayMap v := by
  have H := vecPoly_inj h
  let e := π.symm.trans σ
  apply (mkGH_equiv_iff _ _ (array_sep u) (array_sep v)).mpr
  refine ⟨e,?_⟩
  intro a b
  have h' := congrFun H ((pairIndex n) (π.symm a,π.symm b))
  simp only [orbitVector,Equiv.symm_apply_apply] at h'
  change v.val (σ (π.symm a)) (σ (π.symm b))=u.val a b
  have hpa : π (π.symm a)=a := π.apply_symm_apply a
  have hpb : π (π.symm b)=b := π.apply_symm_apply b
  change u.val (π (π.symm a)) (π (π.symm b))=v.val (σ (π.symm a)) (σ (π.symm b)) at h'
  rw [hpa,hpb] at h'
  exact h'.symm

theorem orbitMin_separates {n m:ℕ} (u v:ArrayType n m)
    (h:∀ i:Fin (SampleCount n),orbitMin u (i.val:ℝ)=orbitMin v (i.val:ℝ)) :
    arrayMap u=arrayMap v := by
  classical
  by_contra hn
  let f := fun p:Perm n×Perm n=>vecPoly (orbitVector u p.1)-vecPoly (orbitVector v p.2)
  have hne : ∀ p,f p≠0 := by
    intro p hp
    exact hn (orbitPol_eq_implies u v _ _ (sub_eq_zero.mp hp))
  let P := ∏ p:Perm n×Perm n,f p
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun p _=>hne p)
  have hd : P.natDegree≤PairDim n * Fintype.card (Perm n×Perm n) := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    have H := Finset.sum_le_sum (s:=Finset.univ) (f:=fun p:Perm n×Perm n=>(f p).natDegree) (g:=fun _ : Perm n×Perm n=>PairDim n)
      (fun p hp=>(Polynomial.natDegree_sub_le (vecPoly (orbitVector u p.1)) (vecPoly (orbitVector v p.2))).trans
        (max_le (vecPoly_deg (orbitVector u p.1)) (vecPoly_deg (orbitVector v p.2))))
    simpa [Nat.mul_comm] using H
  have hr (i:Fin (SampleCount n)) : P.eval (i.val:ℝ)=0 := by
    obtain ⟨π,hπ,hmin⟩ := Finset.exists_mem_eq_inf' (univ_nonempty : (univ:Finset (Perm n)).Nonempty) (fun π=>orbitValue u π (i.val:ℝ))
    obtain ⟨σ,hσ,hmin'⟩ := Finset.exists_mem_eq_inf' (univ_nonempty : (univ:Finset (Perm n)).Nonempty) (fun σ=>orbitValue v σ (i.val:ℝ))
    have H := h i
    unfold orbitMin at H
    rw [hmin,hmin'] at H
    unfold P
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (mem_univ (π,σ))
    change (vecPoly (orbitVector u π)-vecPoly (orbitVector v σ)).eval (i.val:ℝ)=0
    rw [Polynomial.eval_sub]
    exact sub_eq_zero.mpr H
  let Z : Finset ℝ := univ.image (fun i:Fin (SampleCount n)=>(i.val:ℝ))
  have hZ : Z.card=SampleCount n := by
    unfold Z
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; apply Fin.ext; change (a.val:ℝ)=(b.val:ℝ) at h; exact_mod_cast h
  have hsub : Z.val⊆P.roots := by
    intro x hx
    have H : x∈Z := hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp H
    exact (Polynomial.mem_roots hP).mpr (hr i)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hZ] at hcard
  change PairDim n * Fintype.card (Perm n×Perm n)+1≤P.natDegree at hcard
  omega

def orbitFeature {n m:ℕ} (u:ArrayType n m) : Cube (SampleCount n) :=
  ⟨fun i=>orbitMin u (i.val:ℝ)/(1+orbitMin u (i.val:ℝ)),fun i=>by
    have H := orbitMin_nonneg u (show (0:ℝ) ≤ (i.val:ℝ) by positivity)
    have hp : 0<1+orbitMin u (i.val:ℝ) := by linarith
    exact ⟨div_nonneg H hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩⟩

theorem orbitFeature_continuous (n m:ℕ) : Continuous (@orbitFeature n m) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h := orbitMin_continuous (n:=n) (m:=m) (i.val:ℝ)
  exact h.div (continuous_const.add h) (fun x=>by linarith [orbitMin_nonneg x (show (0:ℝ) ≤ (i.val:ℝ) by positivity)])

theorem orbitFeature_iff {n m:ℕ} (u v:ArrayType n m) :
    orbitFeature u=orbitFeature v ↔ arrayMap u=arrayMap v := by
  constructor
  · intro h
    apply orbitMin_separates
    intro i
    have H := congrArg (fun a:Cube (SampleCount n)=>a.val i) h
    change orbitMin u (i.val:ℝ)/(1+orbitMin u (i.val:ℝ))=orbitMin v (i.val:ℝ)/(1+orbitMin v (i.val:ℝ)) at H
    have H1 := orbitMin_nonneg u (show (0:ℝ) ≤ (i.val:ℝ) by positivity)
    have H2 := orbitMin_nonneg v (show (0:ℝ) ≤ (i.val:ℝ) by positivity)
    have H := (div_eq_div_iff (show 1+orbitMin u (i.val:ℝ)≠0 by linarith) (show 1+orbitMin v (i.val:ℝ)≠0 by linarith)).mp H
    nlinarith
  · intro h
    apply Subtype.ext
    funext i
    change orbitMin u (i.val:ℝ)/(1+orbitMin u (i.val:ℝ))=orbitMin v (i.val:ℝ)/(1+orbitMin v (i.val:ℝ))
    rw [orbitMin_equal u v h]

theorem stratum_fd (n m:ℕ) : FinDimCompact (stratum n m) := by
  let q := fun u:ArrayType n m=>(⟨arrayMap u,⟨u,rfl⟩⟩:stratum n m)
  have hq : Continuous q := (arrayMap_continuous n m).subtype_mk _
  have hsurj : Surjective q := by
    rintro ⟨x,⟨u,hu⟩⟩
    exact ⟨u,Subtype.ext hu⟩
  let f := fun x:stratum n m=>orbitFeature (Classical.choose (hsurj x))
  have hf (u:ArrayType n m) : f (q u)=orbitFeature u := by
    apply (orbitFeature_iff _ _).mpr
    exact congrArg Subtype.val (Classical.choose_spec (hsurj (q u)))
  have hquot := hq.isClosedMap.isQuotientMap hq hsurj
  refine ⟨_,f,?_ ,?_⟩
  · apply hquot.continuous_iff.mpr
    have H : f ∘ q=orbitFeature := funext hf
    rw [H]
    exact orbitFeature_continuous n m
  · intro x y he
    obtain ⟨u,hu⟩ := hsurj x
    obtain ⟨v,hv⟩ := hsurj y
    rw [← hu,← hv,hf,hf] at he
    have H := (orbitFeature_iff u v).mp he
    rw [← hu,← hv]
    exact Subtype.ext H

end BCZ
