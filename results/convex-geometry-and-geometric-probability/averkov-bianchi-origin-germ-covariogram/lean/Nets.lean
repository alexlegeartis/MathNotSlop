import Tuples
import Separate
import GenericNet

open Set Metric
open scoped RealInnerProductSpace
namespace Covariogram
noncomputable section

def genericTuple (d n : ℕ) : Set (Fin n→UnitSphere d) :=
  {u| PairSeparate (forms (fun i=>(u i).val)) ∧ TripleSeparate (forms (fun i=>(u i).val))}

theorem genericTuple_dense {d : ℕ} (hd : 3≤d) (n : ℕ) :
    Dense (genericTuple d n) := by
  rw [Metric.dense_iff]
  intro u ε hε
  have hd' : 2<Module.finrank ℝ (E d) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨v,hv,hs⟩ := perturb_tuple hd' hε n (fun i=>(u i).val) (fun i=>(u i).property)
  let a : Fin n→UnitSphere d := fun i=>⟨v i,(hv i).1⟩
  refine ⟨a,?_,?_⟩
  · change dist a u<ε
    apply (dist_pi_lt_iff hε).2
    intro i
    change dist (v i) (u i).val<ε
    rw [dist_comm]
    exact (hv i).2
  · apply sep_from_order v (fun i=>norm_ne_zero_iff.mp (by rw [(hv i).1]; norm_num)) hs (forms v)
    exact forms_apply v

theorem all_generic_nets {d : ℕ} (hd : 3≤d) (η : ℝ) (hη : 0<η) :
    ∃ (n : ℕ) (u : Fin n→E d), Net u η := by
  obtain ⟨n,f,hf,ha⟩ := finite_generic_net (genericTuple d) (genericTuple_dense hd) hη
  refine ⟨n,fun i=>(f i).val,(fun i=>(f i).property),?_,hf.1,hf.2⟩
  intro v hv
  obtain ⟨i,hi⟩ := ha ⟨v,hv⟩
  exact ⟨i,by change dist v (f i).val<η at hi; simpa [dist_eq_norm] using hi⟩

theorem poly_nonempty {d : ℕ} (hd : 3≤d) {K : Body d} {n : ℕ}
    (P : PolyData K n) : 0<n := by
  by_contra! h
  have hn : n=0 := by omega
  subst n
  obtain ⟨R,hR,hr⟩ := radius_exists K
  let e : E d := EuclideanSpace.single (⟨0,by omega⟩ : Fin d) 1
  have he : ‖e‖=1 := by simp [e]
  let x := (R+1)•e
  have hx : x∈carrier K := by
    rw [P.halfspaces]
    exact fun i=>Fin.elim0 i
  have hh := hr x hx
  simp [x,norm_smul,he,abs_of_pos (show 0<R+1 by positivity)] at hh
  norm_num at hh
end
end Covariogram
