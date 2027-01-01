import Model
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Filter MeasureTheory Set Finset
open scoped BigOperators Topology
namespace Lauritzen

def pref (n:ℕ) (ω:Omega) : List ℕ := List.ofFn (fun i:Fin n=>ω i.val)
@[simp] lemma pref_length (n:ℕ) (ω:Omega) : (pref n ω).length=n:=by simp [pref]
lemma pref_get (n:ℕ) (ω:Omega) {i:ℕ} (hi:i<(pref n ω).length) : (pref n ω).get ⟨i,hi⟩=ω i:=by simp [pref,List.get_ofFn]
lemma cyl_iff_pref (x:List ℕ) (ω:Omega) : ω∈cyl x ↔ pref x.length ω=x := by
  constructor
  · intro h
    apply List.ext_get (pref_length ..)
    intro i hi hx; rw [pref_get]; exact h ⟨i,hx⟩
  · intro H i
    have H' := pref_get x.length ω (i:=i.val) (by simpa using i.isLt)
    simpa [H] using H'.symm
lemma pref_take {k n:ℕ} (hk:k≤n) (ω:Omega) : (pref n ω).take k=pref k ω := by
  apply List.ext_get (by simp [List.length_take,hk])
  intro j hj hn
  simp only [List.get_eq_getElem,List.getElem_take,List.getElem_ofFn,pref]

lemma stat_ofFn (h n:ℕ) (x:Fin n→ℕ) : stat h (List.ofFn x)=∑ i:Fin n,(h+i.val+1)*x i := by
  induction n generalizing h with
  | zero => simp [stat]
  | succ n ih =>
    rw [List.ofFn_succ,stat,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,add_zero]
    congr 1; apply sum_congr rfl; intro i hi; congr 1; omega
lemma stat_pref (n:ℕ) (ω:Omega) : stat 0 (pref n ω)=total n ω := by
  rw [pref,stat_ofFn,total]
  simpa only [zero_add] using (Fin.sum_univ_eq_sum_range (fun i:ℕ=>(i+1)*ω i) n)

lemma total_event_partition (n t:ℕ) : totalEvent n t=⋃ x∈fiber 0 n t,cyl x := by
  ext ω; simp only [totalEvent,mem_setOf_eq,mem_iUnion]
  constructor
  · intro h
    refine ⟨pref n ω,(mem_fiber _ _ _ _).mpr ⟨pref_length ..,(stat_pref n ω).trans h⟩,?_⟩
    rw [cyl_iff_pref,pref_length]
  · rintro ⟨x,hx,h⟩
    obtain ⟨hlen,hstat⟩:=(mem_fiber _ _ _ _).mp hx
    rw [cyl_iff_pref,hlen] at h
    rw [←stat_pref,h,hstat]
lemma prefix_event_partition {n t:ℕ} {x:List ℕ} (hn:x.length≤n) :
    cyl x ∩ totalEvent n t = ⋃ z∈prefFiber n t x,cyl z := by
  ext ω; simp only [mem_inter_iff,mem_iUnion,totalEvent,mem_setOf_eq]
  constructor
  · rintro ⟨hx,ht⟩
    refine ⟨pref n ω,?_,?_⟩
    · rw [prefFiber,mem_filter,mem_fiber]
      refine ⟨⟨pref_length ..,(stat_pref _ _).trans ht⟩,?_⟩
      change (pref n ω).take x.length=x
      rw [pref_take hn]; exact (cyl_iff_pref _ _).mp hx
    · rw [cyl_iff_pref,pref_length]
  · rintro ⟨z,hz,hω⟩
    rw [prefFiber,mem_filter,mem_fiber] at hz
    obtain ⟨⟨hlen,hstat⟩,hsel⟩:=hz
    have he := (cyl_iff_pref _ _).mp hω
    rw [hlen] at he
    refine ⟨(cyl_iff_pref _ _).mpr ?_,?_⟩
    · rw [←pref_take hn,he]; exact hsel
    · rw [←stat_pref,he,hstat]
lemma fixed_length_disjoint (ℓ:ℕ) (S:Finset (List ℕ)) (hS:∀ x∈S,x.length=ℓ) :
    Set.PairwiseDisjoint (↑S) cyl := by
  intro a ha b hb hne
  apply Set.disjoint_left.mpr; intro ω hωa hωb
  have ha':=(cyl_iff_pref _ _).mp hωa
  have hb':=(cyl_iff_pref _ _).mp hωb
  rw [hS a ha] at ha'; rw [hS b hb] at hb'
  exact hne (ha'.symm.trans hb')

-- Equivalence bridge: independent Poisson cylinder probabilities yield the
-- required conditional marginals exactly on every positive or zero-mass total.
lemma product_member {q:ℝ} (hq:0<q) {P:Law} (hP:ProductAt q P) : Member P := by
  letI : IsProbabilityMeasure P := ⟨hP.1⟩
  refine ⟨hP.1,?_⟩
  intro n t hn x hk
  rw [prefix_event_partition hk,total_event_partition]
  rw [measureReal_biUnion_finset (fixed_length_disjoint n _ (fun z hz=>(mem_fiber _ _ _ _).mp hz |>.1)) (fun z _=>cyl_measurable z),
      measureReal_biUnion_finset (fixed_length_disjoint n (prefFiber n t x) (fun z hz=>(mem_fiber _ _ _ _).mp (mem_filter.mp hz).1 |>.1)) (fun z _=>cyl_measurable z)]
  have he (z:List ℕ) (hz:z∈fiber 0 n t) : P.real (cyl z)=Real.exp (-moment 0 q 0 n)*q^t*weight z := by
    obtain ⟨hl,hs⟩:=(mem_fiber _ _ _ _).mp hz
    rw [hP.2,productAtom,hl,hs]
  have H1 : ∑ z∈prefFiber n t x,P.real (cyl z) = (Real.exp (-moment 0 q 0 n)*q^t)*∑ z∈prefFiber n t x,weight z := by
    rw [mul_sum]; exact sum_congr rfl (fun z hz=>he z (mem_filter.mp hz).1)
  have H2 : ∑ z∈fiber 0 n t,P.real (cyl z) = (Real.exp (-moment 0 q 0 n)*q^t)*coeff 0 n t := by
    unfold coeff; rw [mul_sum]; exact sum_congr rfl he
  rw [H1,H2,kernel]
  field_simp [(coeff_full_pos hn t).ne']

lemma total_mass_product {q:ℝ} (hq:0<q) {P:Law} (hP:ProductAt q P) (n t:ℕ) :
    P.real (totalEvent n t)=Real.exp (-moment 0 q 0 n)*q^t*coeff 0 n t := by
  letI : IsProbabilityMeasure P := ⟨hP.1⟩
  rw [total_event_partition,measureReal_biUnion_finset (fixed_length_disjoint n _ (fun z hz=>(mem_fiber _ _ _ _).mp hz |>.1)) (fun z _=>cyl_measurable z)]
  unfold coeff; rw [mul_sum]
  apply sum_congr rfl; intro z hz
  obtain ⟨hl,hs⟩:=(mem_fiber _ _ _ _).mp hz
  rw [hP.2,productAtom,hl,hs]

end Lauritzen
