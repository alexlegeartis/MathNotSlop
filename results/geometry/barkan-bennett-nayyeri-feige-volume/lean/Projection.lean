import Geometry
namespace BBN
open Matrix Submodule
open scoped RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace Y]

-- Compress a contraction into the simplex's edge-span, preserving its volume.
theorem contract_reduce (d : Nat) (hd : 0<d) (f : Y→E) (hf : Contract f)
    (s : Fin (d+1)→Y) :
    ∃ g : Y→ED d, Contract g ∧ volume (g ∘ s)=volume (f ∘ s) := by
  let v : Fin d→E := edges (f ∘ s)
  by_cases hv : (Matrix.gram ℝ v).det=0
  · refine ⟨fun _=>0,contract_const _,?_⟩
    change volume (fun _ : Fin (d+1)=> (0:ED d)) = volume (f ∘ s)
    rw [volume_const d hd]
    simp [volume,rawVolume, show (Matrix.gram ℝ (edges (f ∘ s))).det=0 from hv]
  · have hl : LinearIndependent ℝ v := Matrix.linearIndependent_of_det_gram_ne_zero hv
    let K : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    letI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hdim : Module.finrank ℝ K=d := by
      simpa [K] using (finrank_span_eq_card hl)
    let b : OrthonormalBasis (Fin d) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hdim)
    let g : Y→ED d := fun y => b.repr (K.orthogonalProjectionOnto (f y-f (s 0)))
    have hg : Contract g := by
      intro x y
      rw [dist_eq_norm]
      change ‖b.repr (K.orthogonalProjectionOnto (f x-f (s 0))) -
        b.repr (K.orthogonalProjectionOnto (f y-f (s 0)))‖ ≤ _
      rw [←map_sub,LinearIsometryEquiv.norm_map,←map_sub]
      rw [show f x-f (s 0)-(f y-f (s 0))=f x-f y by abel]
      exact (K.norm_orthogonalProjectionOnto_apply_le (f x-f y)).trans (by simpa [dist_eq_norm] using hf x y)
    have hmem (i : Fin d) : v i∈K := Submodule.subset_span ⟨i,rfl⟩
    have hg0 : g (s 0)=0 := by simp [g]
    have hedges (i : Fin d) : edges (g ∘ s) i = b.repr (⟨v i,hmem i⟩ : K) := by
      simp only [edges,Function.comp_apply,hg0,sub_zero]
      change b.repr (K.orthogonalProjectionOnto (v i))=_
      rw [show K.orthogonalProjectionOnto (v i)=⟨v i,hmem i⟩ from
        K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v i,hmem i⟩]
    refine ⟨g,hg,volume_eq_of_gram_eq _ _ ?_⟩
    ext i j
    rw [Matrix.gram_apply,Matrix.gram_apply,hedges,hedges,b.repr.inner_map_map]
    rfl

#print axioms contract_reduce
end BBN
