import CoreFinal
import Trace
import Uniqueness
import Liggett
namespace DK
open Set MeasureTheory
open scoped Classical
abbrev Path := ℕ → Finset ℤ
noncomputable def survival (μ : Measure Path) := μ.real {ω | ∀ t, ω t≠∅}
lemma trace_time (p : Params) (t : ℕ) :
 (law p).real {ω|trace ω t≠∅} ≤ count p true 0 t {0} := by
 change P p {ω|trace ω t≠∅}≤_
 rw [show {ω|trace ω t≠∅} = {ω|(back (env ω) (keep ω) 0 {0} t).Nonempty} by
   ext ω
   change trace ω t≠∅ ↔ (back (env ω) (keep ω) 0 {0} t).Nonempty
   rw [← trace_set ω t]; simp [Finset.nonempty_iff_ne_empty]]
 exact primal_time p t
lemma source_extinction (p : Params) (H : ℕ) (hH : 1≤H)
 (hd : p.d=1/(16*(H:ℝ))) (hK : 100000000≤p.ε*(16*(H:ℝ))^2)
 (μ : Measure Path) [IsProbabilityMeasure μ]
 (init : ∀ S : Finset ℤ, μ.real {ω|ω 0=S} = if S={0} then 1 else 0)
 (step : ∀ (t:ℕ) (S F : Finset ℤ),
   μ.real {ω|ω t=S∧ω (t+1)=F}
     = μ.real {ω|ω t=S}*transKernel ((1-p.ε)*(1+p.d)/2) (1-p.ε) S F) :
 survival μ=0 := by
 let X := fun t ω=>trace ω t
 let Y := fun (t:ℕ) (ω:Path)=>ω t
 have hx (t:ℕ) (S:Finset ℤ) : MeasurableSet {ω|X t ω=S} :=
    trace_meas t (measurableSet_singleton S)
 have hy (t:ℕ) (S:Finset ℤ) : MeasurableSet {ω|Y t ω=S} :=
    (show Measurable (fun ω:Path=>ω t) from measurable_pi_apply t) (measurableSet_singleton S)
 have h0 (S:Finset ℤ) : (law p).real {ω|X 0 ω=S}=μ.real {ω|Y 0 ω=S} := by
    rw [init]
    change P p {ω|trace ω 0=S}=_
    by_cases h : S={0} <;> simp [trace_init,h,eq_comm,P_univ,P_empty]
 have hm := marginal_unique (μ:=law p) (ν:=μ) X Y hx hy _ h0 (trace_cond p) step
 exact survival_vanish (μ:=law p) (ν:=μ) X Y ∅ hx hy (fun t=>hm t ∅)
   (2*(16*H)^2) (fun n=>(trace_time p _).trans (contraction_iterates p H hH hd hK n))

-- The source law is specified by its initial distribution and actual independent
-- site-update kernel; no equation between its survival and arrow-law survival assumed.
theorem crossover {ε : ℝ} (he : 0<ε) (hs : ε ≤ 1/(80000:ℝ)^2)
    (μ : ℝ → Measure Path)
    (prob : ∀ z ∈ Icc 0 (1-ε), IsProbabilityMeasure (μ z))
    (init : ∀ z∈Icc 0 (1-ε), ∀ S : Finset ℤ,
        (μ z).real {ω|ω 0=S} = if S={0} then 1 else 0)
    (step : ∀ z∈Icc 0 (1-ε), ∀ (t:ℕ) (S F : Finset ℤ),
        (μ z).real {ω|ω t=S ∧ ω (t+1)=F} =
         (μ z).real {ω|ω t=S}*transKernel z (1-ε) S F)
    (mono : MonotoneOn (fun z=>survival (μ z)) (Icc 0 (1-ε)))
    (hl : ∀ z∈Icc (1/2:ℝ) 1, z ≤ 1-ε → 4*z*(1-z) ≤ 1-ε →
       (2*z-(1-ε)+Real.sqrt ((1-ε)*((1-ε)-4*z*(1-z))))/(2*z^2) ≤ survival (μ z)) :
    Real.sqrt ε / 160000 ≤ sInf {z : ℝ | z ∈ Icc 0 (1-ε) ∧ 0 < survival (μ z)} - 1/2 ∧
    sInf {z : ℝ | z ∈ Icc 0 (1-ε) ∧ 0 < survival (μ z)} - 1/2 ≤ Real.sqrt ε/2 := by
 obtain ⟨p,H,hH,ep,hd,hK,lo,hi⟩ := choice_window he hs
 let z := (1-ε)*(1+p.d)/2
 have he1 : ε<1 := by rw [← ep]; exact p.he1
 have hz : z∈Icc 0 (1-ε) := ⟨by dsimp [z]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr he1.le) (by linarith [p.hd])) (by norm_num),hi⟩
 letI : IsProbabilityMeasure (μ z) := prob z hz
 have ext : survival (μ z)=0 := by
   apply source_extinction p H hH hd hK
   · exact init z hz
   · simpa [z,ep] using step z hz
 obtain ⟨ne,upper⟩ := holley_liggett (q:=1-ε) (by linarith) (by linarith) (fun z=>survival (μ z)) hl
 rw [show 1-(1-ε)=ε by ring] at upper
 have L := lower_transfer (fun z=>survival (μ z)) _ _ hi mono ext ne
 constructor <;> linarith
end DK
