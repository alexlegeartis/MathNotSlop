import ModelBridge
import Inversion

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal Topology
namespace Lauritzen

-- The source specifies the full n-dimensional conditional distribution. This
-- equivalence checks that requiring its shorter-prefix marginals does not
-- shrink the class of measures.
def FullMember (P:Law) : Prop := P univ=1 ∧ ∀ n t:ℕ,0<n → ∀ x:List ℕ,x.length=n →
  P.real (cyl x ∩ totalEvent n t)=P.real (totalEvent n t)*kernel n t x
lemma cyl_subset_total {n t:ℕ} {z:List ℕ} (hz:z∈fiber 0 n t) : cyl z⊆totalEvent n t := by
  obtain ⟨hl,hs⟩:=(mem_fiber _ _ _ _).mp hz
  intro ω hω
  have he:pref n ω=z:=by rw [←hl]; exact (cyl_iff_pref _ _).mp hω
  change total n ω=t
  rw [←stat_pref,he,hs]
lemma prefFiber_singleton {n t:ℕ} {z:List ℕ} (hz:z∈fiber 0 n t) : prefFiber n t z={z} := by
  classical
  ext a; rw [prefFiber,mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨ha,h⟩
    change a.take z.length=z at h
    have hl := (mem_fiber _ _ _ _).mp ha |>.1
    have hz' := (mem_fiber _ _ _ _).mp hz |>.1
    rwa [List.take_of_length_le (by omega : a.length≤z.length)] at h
  · rintro rfl; exact ⟨hz,by simp [selects]⟩
lemma kernel_full_atom {n t:ℕ} {z:List ℕ} (hz:z∈fiber 0 n t) : kernel n t z=weight z/coeff 0 n t := by
  rw [kernel,prefFiber_singleton hz,Finset.sum_singleton]
lemma kernel_full_formula {n t:ℕ} {z:List ℕ} (hl:z.length=n) :
    kernel n t z=if stat 0 z=t then weight z/coeff 0 n t else 0 := by
  split_ifs with hs
  · exact kernel_full_atom ((mem_fiber _ _ _ _).mpr ⟨hl,hs⟩)
  · have he : prefFiber n t z=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha',h⟩:=mem_filter.mp ha
      obtain ⟨haL,haS⟩:=(mem_fiber _ _ _ _).mp ha'
      change a.take z.length=z at h
      rw [List.take_of_length_le (by omega : a.length≤z.length)] at h
      exact hs (h ▸ haS)
    simp [kernel,he]
lemma model_equiv (P:Law) : FullMember P ↔ Member P := by
  constructor
  · rintro ⟨hp,hfull⟩
    letI : IsProbabilityMeasure P:=⟨hp⟩
    refine ⟨hp,?_⟩
    intro n t hn x hk
    rw [prefix_event_partition hk,
      measureReal_biUnion_finset (fixed_length_disjoint n (prefFiber n t x) (fun z hz=>(mem_fiber _ _ _ _).mp (mem_filter.mp hz).1 |>.1)) (fun z _=>cyl_measurable z)]
    have he (z:List ℕ) (hz:z∈prefFiber n t x) : P.real (cyl z)=P.real (totalEvent n t)*(weight z/coeff 0 n t) := by
      have hz':z∈fiber 0 n t:=(mem_filter.mp hz).1
      have H:=hfull n t hn z ((mem_fiber _ _ _ _).mp hz').1
      rwa [inter_eq_left.mpr (cyl_subset_total hz'),kernel_full_atom hz'] at H
    rw [sum_congr rfl he,←mul_sum,kernel,sum_div]
  · intro H; exact ⟨H.1,fun n t hn x hx=>H.2 n t hn x hx.le⟩
lemma productAtom_is_product (q:ℝ) (x:List ℕ) :
    productAtom q x = atomProduct (fun i=>poissonAtom (q^(i+1))) 0 x := by
  rw [atomProduct_poisson,zero_add,productAtom]
end Lauritzen
