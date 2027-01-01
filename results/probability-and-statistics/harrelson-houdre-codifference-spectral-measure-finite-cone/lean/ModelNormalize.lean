import ModelCore
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

theorem char_neg {I : Type*} (P : Measure (I→ℝ)) (t : I→₀ℝ) :
    characteristic P (-t)=conj (characteristic P t) := by
  unfold characteristic
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  have E : linearTest (-t) x= -linearTest t x := map_neg (testHom x) t
  rw [E,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring_nf

/-- Patch the classical finite-dimensional logarithms by their unique
normalized restrictions to every one-dimensional test line. This proves
the normalized model is not a narrower class of processes. -/
theorem normalized_of_raw (prior : FiniteLogPrior) {I : Type} (P : Measure (I→ℝ))
    (hP : RawID P) : ∃ G : IDLaw I, G.law=P := by
  letI : IsProbabilityMeasure P := hP.1
  have H (d : ℕ) (j : Fin d→I) :
      ∃ L : (Fin d→ℝ)→ℂ, L 0=0 ∧ Continuous L ∧
        (∀ a, Complex.exp (L a)=characteristic P (testMap j a)) ∧
        (∀ N : ℕ, 0<N → ∃ Q : Measure (Fin d→ℝ), IsProbabilityMeasure Q ∧
          ∀ a, finiteChar Q a=Complex.exp (L a/(N:ℂ))) := by
    let Pj := Measure.map (fun x : I→ℝ => fun k => x (j k)) P
    have hproj : Measurable (fun x : I→ℝ => fun k : Fin d => x (j k)) :=
      measurable_pi_lambda _ fun k => measurable_pi_apply (j k)
    have hPr : IsProbabilityMeasure Pj := Measure.isProbabilityMeasure_map hproj.aemeasurable
    have HN (N : ℕ) (hn : 0<N) :
        ∃ Q : Measure (Fin d→ℝ), IsProbabilityMeasure Q ∧
          ∀ a : Fin d→ℝ,(finiteChar Q a)^N=finiteChar Pj a := by
      obtain ⟨Q,hQ,hq⟩ := hP.2 d j N hn
      exact ⟨Q,hQ,fun a => (hq a).trans (char_project P j a).symm⟩
    obtain ⟨L,h0,hcont,hex,hr⟩ := prior d Pj hPr HN
    exact ⟨L,h0,hcont,fun a => (hex a).trans (char_project P j a),hr⟩
  choose L hL0 hLc hLexp hLroot using H
  choose d j a hj using (fun t : I→₀ℝ => testMap_surj t)
  let psi : (I→₀ℝ)→ℂ := fun t => L (d t) (j t) (a t)
  have he (t : I→₀ℝ) (e : ℕ) (k : Fin e→I) (b : Fin e→ℝ) (hb : testMap k b=t) :
      psi t=L e k b := by
    let f := fun r : ℝ => L (d t) (j t) (r • a t)
    let g := fun r : ℝ => L e k (r • b)
    have cf : Continuous f := (hLc _ _).comp (continuous_id.smul continuous_const)
    have cg : Continuous g := (hLc _ _).comp (continuous_id.smul continuous_const)
    have hz : f 0=g 0 := by simp [f,g,hL0]
    have hex (r : ℝ) : Complex.exp (f r)=Complex.exp (g r) := by
      unfold f g
      rw [hLexp,hLexp,testMap_smul,testMap_smul,hj,hb]
    have u := congrFun (curve_log_unique cf cg hz hex) 1
    simpa [psi,f,g] using u
  have h0 : psi 0=0 := by
    rw [he 0 0 (fun k : Fin 0 => k.elim0) 0 (testMap_zero _),hL0]
  have hc (t : I→₀ℝ) : Continuous (fun r : ℝ => psi (r • t)) := by
    have eq : (fun r : ℝ => psi (r • t))=
        fun r : ℝ => L (d t) (j t) (r • a t) := by
      funext r
      exact he _ _ _ _ (by rw [testMap_smul,hj])
    rw [eq]
    exact (hLc _ _).comp (continuous_id.smul continuous_const)
  have hex (t : I→₀ℝ) : Complex.exp (psi t)=characteristic P t := by
    unfold psi; rw [hLexp,hj]
  have hn (t : I→₀ℝ) : psi (-t)=conj (psi t) := by
    have cf := hc (-t)
    have cg : Continuous (fun r : ℝ => conj (psi (r • t))) :=
      Complex.continuous_conj.comp (hc t)
    have hz : psi ((0:ℝ) • (-t))=conj (psi ((0:ℝ) • t)) := by simp [h0]
    have H' (r : ℝ) : Complex.exp (psi (r • (-t)))=Complex.exp (conj (psi (r • t))) := by
      rw [Complex.exp_conj,hex,hex,smul_neg,char_neg]
    simpa only [one_smul] using congrFun (curve_log_unique cf cg hz H') 1
  refine ⟨⟨P,hP.1,psi,h0,hc,hex,hn,?_⟩,rfl⟩
  intro e k N hN
  obtain ⟨Q,hQ,hq⟩ := hLroot e k N hN
  refine ⟨Q,hQ,?_⟩
  intro b
  rw [hq]
  change Complex.exp (L e k b/(N:ℂ))=Complex.exp (psi (testMap k b)/(N:ℂ))
  rw [he _ _ _ _ rfl]

/-- Stationarity of the actual field law implies exponent stationarity;
there is no additional regularity/branch restriction. -/
theorem characteristic_shift (P : Measure (ℤ→ℝ)) (s : ℤ)
    (hs : Measure.map (fun x : ℤ→ℝ => fun j => x (j+s)) P=P) (t : ℤ→₀ℝ) :
    characteristic P (shiftTest s t)=characteristic P t := by
  obtain ⟨d,j,a,rfl⟩ := testMap_surj t
  have et : shiftTest s (testMap j a)=testMap (fun i => j i+s) a := by
    unfold shiftTest testMap
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => shift_single s (j i) (a i)
  rw [et,←char_project,←char_project]
  have E : Measure.map (fun x : ℤ→ℝ => fun i => x (j i+s)) P =
      Measure.map (fun x : ℤ→ℝ => fun i => x (j i)) P := by
    calc
      _ = Measure.map (fun x : ℤ→ℝ => fun i => x (j i))
        (Measure.map (fun x : ℤ→ℝ => fun i => x (i+s)) P) := by
          exact (Measure.map_map (μ:=P)
            (g:=fun x : ℤ→ℝ => fun i : Fin d => x (j i))
            (f:=fun x : ℤ→ℝ => fun i : ℤ => x (i+s))
            (measurable_pi_lambda _ fun i => measurable_pi_apply (j i))
            (measurable_pi_lambda _ fun i => measurable_pi_apply (i+s))).symm
      _ = _ := by rw [hs]
  rw [E]

theorem stationary_from_law (P : IDLaw ℤ)
    (H : ∀ s : ℤ, Measure.map (fun x : ℤ→ℝ => fun j => x (j+s)) P.law=P.law) :
    Stationary P := by
  refine ⟨H,?_⟩
  intro s t
  have cf := P.psi_cont (shiftTest s t)
  have cg := P.psi_cont t
  have hz : P.psi ((0:ℝ) • shiftTest s t)=P.psi ((0:ℝ) • t) := by simp
  have hs (r : ℝ) : r • shiftTest s t=shiftTest s (r • t) := by
    ext i
    simp [shiftTest]
  have hex (r : ℝ) : Complex.exp (P.psi (r • shiftTest s t))=
      Complex.exp (P.psi (r • t)) := by
    rw [P.char_eq,P.char_eq,hs,characteristic_shift _ s (H s)]
  simpa only [one_smul] using congrFun (curve_log_unique cf cg hz hex) 1

end
end Codiff
