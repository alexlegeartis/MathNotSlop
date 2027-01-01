import BackCore
import Count
import Mathlib.Analysis.SpecificLimits.Basic
namespace DK
open MeasureTheory Set Filter
open scoped Topology Classical
def forever : Set Omega := {ω | ∀ t, (back (env ω) (keep ω) 0 {0} t).Nonempty}
lemma primal_time (p : Params) (t : ℕ) :
 P p {ω|(back (env ω) (keep ω) 0 {0} t).Nonempty} ≤ count p true 0 t {0} := by
 let R := fun ω : Omega => fun n => ω (reverseRow t n)
 have mp : (law p).map R = law p := Measure.map_infinitePi_infinitePi_of_inj (reverseRow_inj t)
 have me : Measurable R := by unfold R; fun_prop
 let E := fun y : ℤ => {ω | (0:ℤ) ∈ MR true ω 0 t {-y}}
 have he (y : ℤ) : MeasurableSet (E y) := MR_mem_meas _ _ _ _ _
 have e (y : ℤ) : P p (R ⁻¹' E y) = P p {ω | y ∈ MR true ω 0 t (↑({0}:Finset ℤ))} := by
   have rev : P p (R ⁻¹' E y) = P p (E y) := by
     unfold P
     simp only [measureReal_def]
     rw [← Measure.map_apply me (he y),mp]
   rw [rev]
   simpa [E] using member_shift p true 0 t (-y) y {0}
 have sub : {ω|(back (env ω) (keep ω) 0 {0} t).Nonempty} ⊆ ⋃ y ∈ cone {0} t, R ⁻¹' E y := by
   intro ω h
   obtain ⟨x,hx⟩ := h
   have b := back_congr (revA (env (R ω)) 0 t) (env ω) (revK (keep (R ω)) 0 t)
       (keep ω) 0 t {0}
       (fun i hi => by
         have g : reverseRow t (t-1-i) = i := by unfold reverseRow; split <;> omega
         funext x; simp [revA,env,R,g])
       (fun i hi => by
         have g : reverseRow t (t-1-i) = i := by unfold reverseRow; split <;> omega
         funext x; simp [revK,keep,R,g])
   have a := dual (env (R ω)) (keep (R ω)) 0 t {x} {0}
   rw [reverse_anc,b] at a
   obtain ⟨z,hz,heq⟩ := a.mpr ⟨x,rfl,hx⟩
   have ez : z=0 := heq
   subst z
   obtain ⟨k,hk,hl,hr⟩ := run_loc _ _ _ _ _ _ hz
   have ex : k=x := hk
   have hy : -x ∈ cone {0} t := (mem_cone _ _ _).mpr ⟨0,by simp,by omega,by omega⟩
   refine mem_iUnion₂.mpr ⟨-x,hy,?_⟩
   change (0:ℤ) ∈ MR true (R ω) 0 t {- -x}
   rw [neg_neg]; exact hz
 have v := (P_mono p sub).trans (P_finite_union_le p (cone {0} t) (fun y => R ⁻¹' E y))
 simp_rw [e] at v
 exact v
lemma primal_bound (p : Params) (t : ℕ) : P p forever ≤ count p true 0 t {0} :=
 (P_mono p (show forever ⊆ {ω|(back (env ω) (keep ω) 0 {0} t).Nonempty} from fun _ h=>h t)).trans (primal_time p t)
lemma extinction (p : Params) (T : ℕ)
    (h : ∀ n : ℕ, count p true 0 (n*T) {0} ≤ (1/2:ℝ)^n) : P p forever = 0 := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n =>
    (primal_bound p (n*T)).trans (h n))) (P_nn _ _)
end DK
