import FiniteMax
import Universal
import AlternateModel

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators Topology
namespace PairSampling

lemma dist_ext' {p q:Dist} (h:∀ i,p.p i=q.p i) : p=q:=by
  cases p; cases q; simp only at h; congr; funext i; exact h i
lemma zero_else_mass_one (w:Dist) (i:ℕ) (h:∀j,j≠i→w.p j=0) : w.p i=1 := by
  have H:=w.total.tsum_eq
  rw [tsum_eq_sum (s:={i}) (fun j hj=>h j (Finset.notMem_singleton.mp hj)),sum_singleton] at H; exact H
lemma raceSpec_unique {w y z:Dist} (hY:RaceSpec w y) (hZ:RaceSpec w z) : y=z := by
  apply dist_ext'; intro i
  rcases eq_or_lt_of_le (w.nonneg i) with hzero|hpos
  · rw [hY.1 i hzero.symm,hZ.1 i hzero.symm]
  by_cases h1:w.p i=1
  · have Hzero (j:ℕ) (hne:j≠i):w.p j=0 := by
      have H:=mass_add_compl w.nonneg w.total.summable {i}
      rw [w.total.tsum_eq,mass_singleton,h1] at H
      have Hm:=masked_le_mass w {i}ᶜ j
      rw [show mass w.p {i}ᶜ=0 by linarith] at Hm
      simp [mask,hne] at Hm; exact le_antisymm Hm (w.nonneg j)
    rw [zero_else_mass_one y i (fun j hj=>hY.1 j (Hzero j hj)),zero_else_mass_one z i (fun j hj=>hZ.1 j (Hzero j hj))]
  have hp0 : 0<mass w.p {i}:=by rw [mass_singleton]; exact hpos
  have hp1 : mass w.p {i}<1:=by rw [mass_singleton]; exact lt_of_le_of_ne (dist_le_one w i) h1
  obtain ⟨U,V,hU,hV,hy⟩:=hY.2.2 {i} hp0 hp1
  obtain ⟨U',V',hU',hV',hz⟩:=hZ.2.2 {i} hp0 hp1
  rw [←mass_singleton y.p i,←mass_singleton z.p i,hy,hz]
  have heU (t:ℝ) (ht:0<t) : surv U t=surv U' t := (hU t ht).trans (hU' t ht).symm
  have heV (t:ℝ) (ht:0<t) : surv V t=surv V' t := (hV t ht).trans (hV' t ht).symm
  have H1:race U V=race U' V:=le_antisymm (race_first_le U' U V (fun t ht=>(heU t ht).symm.le)) (race_first_le U U' V (fun t ht=>(heU t ht).le))
  have H2:race U' V=race U' V':=expect_eq_pos U' heV
  exact H1.trans H2

-- Literal total variation as supremum over all events, attained by the
-- positive-difference event on a countable discrete color space.
lemma tv_abs_le (w y:Dist) (B:Set ℕ) : |mass w.p B-mass y.p B|≤discrepancy w y := by
  apply abs_le.mpr
  refine ⟨?_,group_diff_le w y B⟩
  have hw:=mass_add_compl w.nonneg w.total.summable B
  have hy:=mass_add_compl y.nonneg y.total.summable B
  rw [w.total.tsum_eq] at hw; rw [y.total.tsum_eq] at hy
  linarith [group_diff_le w y Bᶜ]
lemma tv_isGreatest (w y:Dist) : IsGreatest {d:ℝ|∃ B:Set ℕ,d=|mass w.p B-mass y.p B|} (discrepancy w y) := by
  refine ⟨⟨positiveGroup w y,(abs_of_nonneg (discrepancy_nonneg w y)).symm⟩,?_⟩
  rintro d ⟨B,rfl⟩; exact tv_abs_le w y B

lemma singleton_alphabet {p y:Dist} (hs:Supported p 0) (spec:RaceSpec (squareDist p) y) : discrepancy (squareDist p) y=0 := by
  let w:=squareDist p
  have hw (i:ℕ) (hi:i≠0):w.p i=0:=square_supports hs i (Nat.pos_of_ne_zero hi)
  have hy (i:ℕ) (hi:i≠0):y.p i=0:=spec.1 i (hw i hi)
  have H:w=y:=dist_ext' fun i=>by
    by_cases h:i=0
    · subst i; rw [zero_else_mass_one w 0 hw,zero_else_mass_one y 0 hy]
    · rw [hw i h,hy i h]
  change discrepancy w y=0; rw [H]; unfold discrepancy; ring

-- Literal source sequential sock model: the first repeated color is returned.
def duplicateAt (ω:Omega) (k:ℕ) : Prop := ∃ j<k,ω j=ω k
def firstSock (B:Set ℕ) : Set Omega := {ω|∃ k,duplicateAt ω k ∧ (∀ j<k,¬duplicateAt ω j) ∧ ω k∈B}
def SockSpec (p y:Dist) (P:SamplingLaw) : Prop := IID p P ∧ ∀ B:Set ℕ,mass y.p B=P.real (firstSock B)
-- Existence of the actual countable independent sample and its first duplicate
-- law is the original model (Arratia-DeSalvo v1 pp3–4, Eq3; v2 likewise).
def SockPrior : Prop := ∀ p:Dist,∃ P:SamplingLaw,∃ y:Dist,SockSpec p y P
-- Exact old Poissonization identity (Arratia-DeSalvo v1/v2 §7 Th2 proof,
-- p14, second-arrival exponential holding times and independent color
-- streams), plus source Eq5 equal-rate symmetry. Nothing about discrepancy
-- is assumed. The countable extension uses countable group intersections.
def PoissonLinkPrior : Prop := ∀ p y:Dist,∀ P:SamplingLaw,SockSpec p y P→RaceSpec (squareDist p) y
lemma linked_poisson (exist:SockPrior) (link:PoissonLinkPrior) : PoissonRacePrior := by
  intro w hv
  obtain ⟨P,y,hy⟩:=exist (unsquare w hv)
  have H:=link _ _ _ hy
  rw [show squareDist (unsquare w hv)=w from dist_ext' (square_unsquare w hv)] at H
  exact ⟨y,H⟩

-- The exact finite original theorem stated directly for the discrete
-- sampling process; the maximizing law exists and the inequality and
-- uniqueness hold for every actual such law.
theorem sock_finite (gamma:GammaPrior) (exist:SockPrior) (link:PoissonLinkPrior) (n:ℕ) (hn:0<n) :
    ∃ (r:ℝ) (hr:1<r), (∃ (P:SamplingLaw) (y:Dist), SockSpec (shapeDist n r (by linarith)) y P ∧
      discrepancy (squareDist (shapeDist n r (by linarith))) y=finiteRaw n r) ∧
      ∀ p y:Dist, ∀ P:SamplingLaw, Supported p n → SockSpec p y P →
        discrepancy (squareDist p) y≤finiteRaw n r ∧
          (discrepancy (squareDist p) y=finiteRaw n r → AtShape p n r) := by
  obtain ⟨r,hr,⟨Y,hY,HD⟩,hmax⟩:=finite_maximum gamma (linked_poisson exist link) n hn
  let p:=shapeDist n r (by linarith)
  obtain ⟨P,Z,hZ⟩:=exist p
  have he:Z=Y:=raceSpec_unique (link _ _ _ hZ) hY
  refine ⟨r,hr,⟨P,Z,hZ,?_⟩,?_⟩
  · rwa [he]
  · intro p y P hs h; exact hmax p y hs (link p y P h)

theorem sock_universal (gamma:GammaPrior) (exist:SockPrior) (link:PoissonLinkPrior) :
    ∃ c:ℝ,0<c ∧ 0<dustRaw c ∧ dustRaw c<1 ∧
      (∀ d,0<d → dustRaw d≤dustRaw c) ∧
      (∀ p y:Dist,∀ P:SamplingLaw,SockSpec p y P → discrepancy (squareDist p) y<dustRaw c) ∧
      ∀ ε:ℝ,0<ε → ∃ n:ℕ,∃ r:ℝ,∃ hr:0<r,1<r ∧ ∃ P:SamplingLaw,∃ y:Dist,
          SockSpec (shapeDist (n+1) r hr) y P ∧ dustRaw c-ε<discrepancy (squareDist (shapeDist (n+1) r hr)) y := by
  obtain ⟨c,hc,hpos,hlt,hmax,hupper,happrox⟩:=universal_maximum gamma (linked_poisson exist link)
  refine ⟨c,hc,hpos,hlt,hmax,fun p y P h=>hupper p y (link p y P h),?_⟩
  intro ε hε
  obtain ⟨n,r,hr,hr1,Y,hY,hval⟩:=happrox ε hε
  obtain ⟨P,Z,hZ⟩:=exist (shapeDist (n+1) r hr)
  have he:Z=Y:=raceSpec_unique (link _ _ _ hZ) hY
  exact ⟨n,r,hr,hr1,P,Z,hZ,by rwa [he]⟩
end PairSampling
