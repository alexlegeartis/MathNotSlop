import Relabel
import AlternateBound

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace PairSampling

-- All actual M1/M2 laws, including the one-color boundary case.
theorem singleton_solution (link:PoissonLinkPrior) {p y:Dist} {P:SamplingLaw}
    (hs:Supported p 0) (h:SockSpec p y P) : discrepancy (squareDist p) y=0 :=
  singleton_alphabet hs (link p y P h)

-- C2/C3: for each alphabet size n+1 the scalar extremizer is unique;
-- all probability laws attaining it, and only those, have the stated shape.
theorem finite_solution (gamma:GammaPrior) (exist:SockPrior) (link:PoissonLinkPrior)
    (n:ℕ) (hn:0<n) :
    ∃ (r:ℝ) (hr:1<r), (∀ s,1<s → finiteRaw n s≤finiteRaw n r) ∧
      (∀ s,1<s → finiteRaw n s=finiteRaw n r → s=r) ∧
      StrictMonoOn (finiteRaw n) (Ioo 1 r) ∧ StrictAntiOn (finiteRaw n) (Ioi r) ∧
      (∃ (P:SamplingLaw) (y:Dist), SockSpec (shapeDist n r (by linarith)) y P ∧
        discrepancy (squareDist (shapeDist n r (by linarith))) y=finiteRaw n r) ∧
      ∀ p y:Dist,∀ P:SamplingLaw,Supported p n → SockSpec p y P →
        discrepancy (squareDist p) y≤finiteRaw n r ∧
        (discrepancy (squareDist p) y=finiteRaw n r ↔ AtShape p n r) := by
  obtain ⟨r,hr,hmax,hu,hl,hh⟩:=finite_unique n hn
  obtain ⟨s,hs,⟨P,Y,hY,hval⟩,hS⟩:=sock_finite gamma exist link n hn
  have hrs:0<r:=by linarith
  let p:=shapeDist n r hrs
  obtain ⟨Q,Z,hZ⟩:=exist p
  have HD:=shape_discrepancy gamma n hn hr (link p Z Q hZ)
  have hsup:Supported p n:=by intro j hj; change shapeP n r j=0; simp [shapeP,show j≠0 by omega,not_le.mpr hj]
  have H:= (hS p Z Q hsup hZ).1
  rw [HD] at H
  have hsr:s=r:=hu s hs (le_antisymm (hmax s hs) H)
  subst s
  refine ⟨r,hr,hmax,hu,hl,hh,⟨Q,Z,hZ,HD⟩,?_⟩
  intro p' y P' hpp hspec
  obtain ⟨hupper,hnecessary⟩:=hS p' y P' hpp hspec
  refine ⟨hupper,⟨hnecessary,?_⟩⟩
  intro hshape
  obtain ⟨i,hi,hgroup⟩:=relabeled_group_diff gamma hn hrs hshape (link p' y P' hspec)
  exact le_antisymm hupper (hgroup ▸ group_diff_le (squareDist p') y {i})

-- C1, source Eq.25 (v2): sharp supremum of all countable color laws,
-- not attained by any discrete law; finite witnesses approximate arbitrarily.
theorem universal_solution (gamma:GammaPrior) (exist:SockPrior) (link:PoissonLinkPrior) :
    ∃ c:ℝ,0<c ∧ 0<dustRaw c ∧ dustRaw c<1 ∧
      (∀ d,0<d → dustRaw d≤dustRaw c) ∧
      (∀ d,0<d → dustRaw d=dustRaw c → d=c) ∧
      StrictMonoOn dustRaw (Ioo 0 c) ∧ StrictAntiOn dustRaw (Ioi c) ∧
      (∀ p y:Dist,∀ P:SamplingLaw,SockSpec p y P → discrepancy (squareDist p) y<dustRaw c) ∧
      ∀ ε:ℝ,0<ε → ∃ n:ℕ,∃ r:ℝ,∃ hr:0<r,1<r ∧ ∃ P:SamplingLaw,∃ y:Dist,
          SockSpec (shapeDist (n+1) r hr) y P ∧ dustRaw c-ε<discrepancy (squareDist (shapeDist (n+1) r hr)) y := by
  obtain ⟨c,hc,hmax,hu,hl,hh⟩:=dust_unique
  obtain ⟨d,hd,hpos,hlt,hD,hupper,happrox⟩:=sock_universal gamma exist link
  have he:d=c:=hu d hd (le_antisymm (hmax d hd) (hD c hc))
  subst d
  exact ⟨c,hc,hpos,hlt,hmax,hu,hl,hh,hupper,happrox⟩

-- The exact asymptotics of the maximizing alphabet family, including
-- monotonicity of the maximal values and the original p0 normalization.
theorem optimal_scale_solution (gamma:GammaPrior) :
    ∃ (c:ℝ) (r:ℕ→ℝ),0<c ∧ (∀ n,1<r n) ∧
      (∀ d,0<d → dustRaw d≤dustRaw c) ∧
      (∀ n s,1<s → finiteRaw (n+1) s≤maxValue r n) ∧
      StrictMono (maxValue r) ∧ Tendsto (maxValue r) atTop (𝓝 (dustRaw c)) ∧
      Tendsto (maxScale r) atTop (𝓝 c) ∧
      Tendsto (fun n:ℕ=>Real.sqrt (n+1:ℕ)*shapeP (n+1) (r n) 0) atTop (𝓝 c) := by
  obtain ⟨c,hc,hmax,hu,hl,hh⟩:=dust_unique
  have H (n:ℕ):∃ r:ℝ,1<r ∧ ∀ s,1<s → finiteRaw (n+1) s≤finiteRaw (n+1) r:=by
    obtain ⟨r,hr,hmax,_,_,_⟩:=finite_unique (n+1) (by omega)
    exact ⟨r,hr,hmax⟩
  choose r hr using H
  exact ⟨c,r,hc,fun n=>(hr n).1,hmax,fun n s hs=>(hr n).2 s hs,
    maximizing_scale gamma (fun n=>(hr n).1) (fun n s hs=>(hr n).2 s hs) hc hmax hu hl hh⟩

-- C4: actual deterministic left/right order, same countable law on both
-- sides. The inequality is independent of the existence input.
theorem alternate_solution (exist:AlternatePrior) (p:Dist) :
    (∃ P:SamplingLaw,∃ y:Dist,AltSpec p y P) ∧
    ∀ P:SamplingLaw,∀ y:Dist,AltSpec p y P → discrepancy (squareDist p) y≤255/256 :=
  ⟨exist p,fun P y h=>alternating_bound h⟩

#print axioms tv_isGreatest
#print axioms firstSock_meas
#print axioms firstAlt_meas
#print axioms singleton_solution
#print axioms finite_solution
#print axioms universal_solution
#print axioms optimal_scale_solution
#print axioms scaledCurve_limit
#print axioms maximizing_scale
#print axioms shape_discrepancy
#print axioms finite_raw_formula
#print axioms dust_raw_formula
#print axioms alternating_bound
#print axioms alternate_solution
end PairSampling
