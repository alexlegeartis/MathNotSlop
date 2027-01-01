import WickModel
open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Set Finset
namespace MS
noncomputable section

variable {n : ℕ} {S : Type} [Fintype S]
lemma graphMon_base (G : MultiGraph) (w : S→ℝ) (u : S→E n) (hw : ∀ s,0≤w s) (hu : ∀ s,‖u s‖=1) (hi : FiniteIso w u) :
    (fun a=>graphMon G (u∘a))=baseProd (isoFrame w u hw hu hi) G (fun _=>dotBilin n) := rfl
lemma graphMon_cross (G : MultiGraph) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    (fun a=>graphMon G (b∘a))=baseProd (basisFrame b) G (fun _=>dotBilin n) := rfl

theorem weighted_graph_compare (prior : SpanningInput) (w : S→ℝ) (u : S→E n) (hw : ∀ s,0≤w s) (hu : ∀ s,‖u s‖=1) (hi : FiniteIso w u)
    (b : OrthonormalBasis (Fin n) ℝ (E n)) (G : MultiGraph) (he : G.EvenCut) (a : ℕ→S) (c : ℕ→Fin n) :
    integrate w G.vertices.toList (fun a=>graphMon G (u∘a)) a ≤ integrate (fun _=>1) G.vertices.toList (fun a=>graphMon G (b∘a)) c := by
  rw [graphMon_base G w u hw hu hi,graphMon_cross]
  exact (le_abs_self _).trans (dot_graph_compare prior w u hw hu hi b G he a c)

def mixedPower (D : AngularData n) (μ : Measure (U n)) (r : ℕ) (j : ℕ→ℕ) : ℝ :=
    ∫ x : U n,∏ i∈range r,aPower μ (j i) (x:E n) ∂D.σ
def mixedBasis (D : AngularData n) (b : OrthonormalBasis (Fin n) ℝ (E n)) (r : ℕ) (j : ℕ→ℕ) : ℝ :=
    ∫ x : U n,∏ i∈range r,basisPower b (j i) (x:E n) ∂D.σ

lemma degree_budget (r : ℕ) (j : ℕ→ℕ) (i : ℕ) (hi : i∈range r) : 2*j i≤2+∑ k∈range r,2*j k := by
  exact (single_le_sum (f:=fun k=>2*j k) (fun k hk=>Nat.zero_le _) hi).trans (by omega)
lemma cubature_aPower {d : ℕ} {μ : Measure (U n)} (C : Cubature μ d) {j : ℕ} (hj : 2*j≤d) :
    aPower μ j=finitePower C.w (fun s=>(C.u s:E n)) j := funext fun x=>C.exactMom x (2*j) hj
lemma basis_finitePower (b : OrthonormalBasis (Fin n) ℝ (E n)) (j : ℕ) : basisPower b j=finitePower (fun _=>1) b j := by
  funext x; simp [basisPower,finitePower]

theorem mixed_compare (prior : SpanningInput) (cub : CubatureInput) (D : AngularData n) (μ : Measure (U n)) [IsFiniteMeasure μ]
    (hi : IsoMeasure μ) (hn : 0<n) (b : OrthonormalBasis (Fin n) ℝ (E n)) (r : ℕ) (j : ℕ→ℕ) (hj : ∀ i∈range r,0<j i) :
    mixedPower D μ r j ≤ mixedBasis D b r j := by
  let d := 2+∑ k∈range r,2*j k
  obtain ⟨C⟩ := cub n μ d
  have hd : 2≤d := by unfold d; omega
  obtain ⟨s₀⟩ := C.nonempty hd hi hn
  let c₀ : Fin n := ⟨0,hn⟩
  obtain ⟨m,G,R,hR,hG,hW,hquad⟩ := D.wick r j hj
  have hw1 := wick_weighted D (fun k=>(hG k).1) hW C.w (fun s=>(C.u s:E n)) (fun _=>s₀)
  have hw2 := wick_weighted D (fun k=>(hG k).1) hW (fun _=>1) b (fun _=>c₀)
  have hL : mixedPower D μ r j = ∫ x : U n,∏ i∈range r,finitePower C.w (fun s=>(C.u s:E n)) (j i) (x:E n) ∂D.σ := by
    apply integral_congr_ae; apply ae_of_all; intro x
    apply prod_congr rfl; intro i hi'
    exact congrFun (cubature_aPower C (degree_budget r j i hi')) _
  have hU : mixedBasis D b r j = ∫ x : U n,∏ i∈range r,finitePower (fun _=>1) b (j i) (x:E n) ∂D.σ := by
    simp [mixedBasis,basis_finitePower]
  refine le_of_mul_le_mul_left ?_ hR
  rw [hL,hU,hw1,hw2]
  apply sum_le_sum; intro k hk
  exact weighted_graph_compare prior C.w _ C.nonneg (fun s=>unit_norm _) (C.iso hd hi) b (G k) (hG k).2 _ _

-- A genuine strictness term. Its value for the canonical four parallel
-- edge graph is the fourth-power pair integral.
lemma quadGraph_eval (w : S→ℝ) (u : S→E n) (a : ℕ→S) :
    integrate w quadG.vertices.toList (fun a=>graphMon quadG (u∘a)) a =
      ∑ s,∑ t,w s*w t*(inner ℝ (u s) (u t))^4 := by
  have hp : quadG.vertices.toList.Perm [0,1] := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (by decide)).mpr
    intro v; change (v∈(range 2).toList) ↔ v∈[0,1]; simp; omega
  rw [int_perm w hp]
  have he (z : ℕ→E n) : graphMon quadG z=(inner ℝ (z 0) (z 1))^4 := by
    simp [graphMon,quadG,prod_const]
  simp_rw [he]
  simp only [integrate,avg,Function.comp_apply,Function.update_self,Function.update_of_ne (by decide : (1:ℕ)≠0)]
  simp only [Function.update_of_ne (by decide : (0:ℕ)≠1),Function.update_self,Finset.mul_sum,mul_left_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro s hs; apply sum_congr rfl; intro t ht; ring
lemma quadBasis_eval (b : OrthonormalBasis (Fin n) ℝ (E n)) (c : ℕ→Fin n) :
    integrate (fun _=>1) quadG.vertices.toList (fun a=>graphMon quadG (b∘a)) c=(n:ℝ) := by
  rw [quadGraph_eval]
  simp only [one_mul]
  have hh (s t : Fin n) : inner ℝ (b s) (b t) = if s=t then 1 else 0 := basis_dot b s t
  simp [hh]

def fourth {n : ℕ} (μ : Measure (U n)) : ℝ := ∫ x : U n,aPower μ 2 (x:E n) ∂μ
lemma fourth_cubature {d : ℕ} {μ : Measure (U n)} [IsFiniteMeasure μ] (C : Cubature μ d) (hd : 4≤d) :
    fourth μ=∑ s,∑ t,C.w s*C.w t*(inner ℝ (C.u s:E n) (C.u t:E n))^4 := by
  unfold fourth
  rw [cubature_aPower C hd]
  unfold finitePower
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    -- directional fourth-power quadrature in the other variable
    have he (s : Fin C.m) : (∫ x : U n,(inner ℝ (x:E n) (C.u s:E n))^4 ∂μ)=∑ t,C.w t*(inner ℝ (C.u s:E n) (C.u t:E n))^4 := by
      calc
        _ = ∫ x : U n,(inner ℝ (C.u s:E n) (x:E n))^4 ∂μ := by apply integral_congr_ae; apply ae_of_all; intro x; change (inner ℝ (x:E n) (C.u s:E n))^4 = (inner ℝ (C.u s:E n) (x:E n))^4; rw [real_inner_comm]
        _ = _ := C.exactMom _ 4 hd
    simp_rw [he,Finset.mul_sum,mul_assoc]
  · intro s hs
    have h := pow_inner_integrable μ (C.u s:E n) 4
    apply Integrable.const_mul
    exact h.congr (ae_of_all _ (fun x=>by change (inner ℝ (C.u s:E n) (x:E n))^4 = (inner ℝ (x:E n) (C.u s:E n))^4; rw [real_inner_comm]))

theorem mixed_strict_two (prior : SpanningInput) (cub : CubatureInput) (D : AngularData n) (μ : Measure (U n)) [IsFiniteMeasure μ]
    (hi : IsoMeasure μ) (hn : 0<n) (b : OrthonormalBasis (Fin n) ℝ (E n)) (hstrict : fourth μ<(n:ℝ)) :
    mixedPower D μ 2 (fun _=>2) < mixedBasis D b 2 (fun _=>2) := by
  obtain ⟨C⟩ := cub n μ 4
  obtain ⟨s₀⟩ := C.nonempty (by norm_num) hi hn
  let c₀ : Fin n := ⟨0,hn⟩
  obtain ⟨m,G,R,hR,hG,hW,hquad⟩ := D.wick 2 (fun _=>2) (by simp)
  obtain ⟨k₀,hk₀⟩ := hquad rfl rfl rfl
  have hw1 := wick_weighted D (fun k=>(hG k).1) hW C.w (fun s=>(C.u s:E n)) (fun _=>s₀)
  have hw2 := wick_weighted D (fun k=>(hG k).1) hW (fun _=>1) b (fun _=>c₀)
  have hL : mixedPower D μ 2 (fun _=>2) = ∫ x : U n,∏ i∈range 2,finitePower C.w (fun s=>(C.u s:E n)) ((fun _ : ℕ=>2) i) (x:E n) ∂D.σ := by
    unfold mixedPower; simp_rw [cubature_aPower C (show 2*2≤4 by norm_num)]
  have hU : mixedBasis D b 2 (fun _=>2) = ∫ x : U n,∏ i∈range 2,finitePower (fun _=>1) b ((fun _ : ℕ=>2) i) (x:E n) ∂D.σ := by simp [mixedBasis,basis_finitePower]
  refine lt_of_mul_lt_mul_left ?_ hR.le
  rw [hL,hU,hw1,hw2]
  apply sum_lt_sum
  · intro k hk
    exact weighted_graph_compare prior C.w _ C.nonneg (fun _=>unit_norm _) (C.iso (by norm_num) hi) b (G k) (hG k).2 _ _
  · refine ⟨k₀,mem_univ _,?_⟩
    rw [hk₀,quadGraph_eval,quadBasis_eval,←fourth_cubature C (by norm_num)]
    exact hstrict

end
end MS
