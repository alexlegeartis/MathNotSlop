import PMFRatio
import Mathlib.Topology.Sequences

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace Lauritzen

lemma monotone_nat_dichotomy (t:ℕ→ℕ) (ht:Monotone t) :
    (∃ y:ℕ,∀ᶠ i in atTop,t i=y) ∨ Tendsto t atTop atTop := by
  classical
  by_cases H:∀ b:ℕ,∃ i:ℕ,b≤t i
  · right; apply tendsto_atTop.2; intro b
    obtain ⟨i,hi⟩:=H b
    exact (eventually_ge_atTop i).mono (fun j hj=>hi.trans (ht hj))
  · left
    push_neg at H
    obtain ⟨b,hb⟩:=H
    let y:=Nat.findGreatest (fun y=>∃ i,t i=y) b
    have Hspec : ∃ i,t i=y:=Nat.findGreatest_spec (P:=fun y=>∃ i,t i=y) (show t 0≤b by have:=hb 0; omega) ⟨0,rfl⟩
    obtain ⟨i,hi⟩:=Hspec
    refine ⟨y,(eventually_ge_atTop i).mono ?_⟩
    intro j hj
    exact le_antisymm (Nat.le_findGreatest (show t j≤b by have:=hb j; omega) ⟨j,rfl⟩) (hi ▸ ht hj)

lemma finite_limit {n t:ℕ→ℕ} (hn:Tendsto n atTop atTop) {y:ℕ} (hy:∀ᶠ i in atTop,t i=y)
    {P:Law} (hP:P Set.univ=1) (hK:∀ x:List ℕ,Tendsto (fun i=>kernel (n i) (t i) x) atTop (𝓝 (P.real (cyl x)))) : FiniteAt y P := by
  refine ⟨hP,?_⟩
  intro x
  let m:=max 1 (max y x.length)
  have he : ∀ᶠ i in atTop,kernel (n i) (t i) x=kernel m y x := by
    filter_upwards [hy,(tendsto_atTop.1 hn) m] with i hi hni
    rw [hi]; exact kernel_stable (by unfold m; omega) (by unfold m; omega) hni (by unfold m; omega)
  exact tendsto_nhds_unique (hK x) (tendsto_const_nhds.congr' (he.mono fun _ H=>H.symm))

lemma poisson_first_atTop_zero (a:ℕ) : Tendsto (fun q:ℝ=>productAtom q [a]) atTop (𝓝 0) := by
  simp_rw [productAtom_single,mul_comm (Real.exp _)]
  simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).div_const (a.factorial:ℝ)

lemma bound_parameters {q:ℕ→ℝ} {a:ℕ} {p:ℝ} (hp:0<p)
    (h:Tendsto (fun i=>productAtom (q i) [a]) atTop (𝓝 p)) : ∃ B:ℝ,∀ᶠ i in atTop,q i≤B := by
  have H := (poisson_first_atTop_zero a).eventually (Iio_mem_nhds (show (0:ℝ)<p/2 by linarith))
  obtain ⟨B,hB⟩:=eventually_atTop.1 H
  refine ⟨B,?_⟩
  filter_upwards [h.eventually (Ioi_mem_nhds (show p/2<p by linarith))] with i hi
  by_contra! hqi
  have H := hB _ hqi.le
  linarith

lemma infinite_limit (inv:ProductInversionPrior) (gauss:GaussianTransformPrior)
    {n t:ℕ→ℕ} (hn:Tendsto n atTop atTop) (hnpos:∀ i,0<n i) (ht:Tendsto t atTop atTop)
    {P:Law} (hP:P Set.univ=1) (hK:∀ x:List ℕ,Tendsto (fun i=>kernel (n i) (t i) x) atTop (𝓝 (P.real (cyl x)))) :
    ∃ θ:ℝ,1≤θ ∧ ProductAt θ P := by
  obtain ⟨q,hq,hmean⟩:=saddle_exists_seq hnpos ht
  have hqp : ∀ᶠ i in atTop,0<q i := Eventually.of_forall hq
  have hprod (x:List ℕ) : Tendsto (fun i=>productAtom (q i) x) atTop (𝓝 (P.real (cyl x))) :=
    atom_limit_of_kernel inv gauss x hqp hn ht hmean (hK x)
  obtain ⟨a,ha⟩:=first_atom P hP
  obtain ⟨B,hB⟩:=bound_parameters ha (hprod [a])
  have Hmem : ∀ᶠ i in atTop,q i∈Set.Icc (0:ℝ) B := hB.mono (fun i hi=>⟨(hq i).le,hi⟩)
  obtain ⟨θ,hθ,φ,hφ,hconv⟩:=isCompact_Icc.tendsto_subseq' Hmem.frequently
  have hφt:Tendsto φ atTop atTop:=hφ.tendsto_atTop
  have hθ1:1≤θ := by
    by_contra! hbad
    let c:ℝ:=(θ+1)/2
    have hc:θ<c:=by unfold c; linarith
    have hc1:c<1:=by unfold c; linarith
    have hqC : ∀ᶠ i in atTop,q (φ i)<c := hconv.eventually (Iio_mem_nhds hc)
    have ht' : Tendsto (fun i=>(t (φ i):ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop.comp ht).comp hφt
    have hT := (tendsto_atTop.1 ht') (((1-c)⁻¹)^2+1)
    have hm' := hφt.eventually hmean
    have hfalse : ∀ᶠ i : ℕ in atTop,False := by
      filter_upwards [hqC,hT,hm'] with i hi hti hmi
      have H:=geom1 (hq (φ i)).le (hi.trans hc1) (n (φ i))
      have Hinv : (1-q (φ i))⁻¹≤(1-c)⁻¹:=inv_anti₀ (by linarith) (by linarith)
      have Hpow:=pow_le_pow_left₀ (show 0≤(1-q (φ i))⁻¹ from inv_nonneg.mpr (by linarith)) Hinv 2
      change moment 1 (q (φ i)) 0 (n (φ i))=(t (φ i):ℝ) at hmi
      rw [hmi] at H
      linarith
    obtain ⟨_,hf⟩:=hfalse.exists
    exact hf
  refine ⟨θ,hθ1,hP,?_⟩
  intro x
  have H1: Tendsto (fun i=>productAtom (q (φ i)) x) atTop (𝓝 (P.real (cyl x))) := (hprod x).comp hφt
  have H2: Tendsto (fun i=>productAtom (q (φ i)) x) atTop (𝓝 (productAtom θ x)) := (productAtom_continuous x).continuousAt.tendsto.comp hconv
  exact tendsto_nhds_unique H1 H2

-- The exact new inclusion: every actual extreme probability measure belongs
-- to one of the cylinder-defined families. The proof uses the earlier
-- tail-boundary theorem, the derived uniform LLT, and nothing about the
-- unknown exhaustion as an assumption.
theorem extreme_exhaustion (boundary:BoundaryPrior) (inv:ProductInversionPrior)
    (gauss:GaussianTransformPrior) {P:Law} (hP:Extreme P) :
    (∃ θ:ℝ,1≤θ ∧ ProductAt θ P) ∨ ∃ y:ℕ,FiniteAt y P := by
  obtain ⟨ω,hK⟩:=boundary P hP
  let n:=fun i:ℕ=>i+1
  let t:=fun i:ℕ=>total (n i) ω
  have hn : Tendsto n atTop atTop := tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun i hi=>by dsimp [n]; omega))
  have hm : Monotone t:= (total_mono ω).comp (fun a b hab=>by dsimp [n]; omega)
  rcases monotone_nat_dichotomy t hm with ⟨y,hy⟩|ht
  · right; exact ⟨y,finite_limit hn hy hP.1.1 hK⟩
  · left; exact infinite_limit inv gauss hn (by intro i; exact Nat.succ_pos i) ht hP.1.1 hK

theorem extreme_classification (boundary:BoundaryPrior) (listed:ListedPrior) (inv:ProductInversionPrior)
    (gauss:GaussianTransformPrior) (P:Law) :
    Extreme P↔ (∃ θ:ℝ,1≤θ ∧ ProductAt θ P) ∨ ∃ y:ℕ,FiniteAt y P := by
  constructor
  · exact extreme_exhaustion boundary inv gauss
  · rintro (⟨θ,hθ,hprod⟩|⟨y,hy⟩)
    · exact listed.1 θ hθ P hprod
    · exact listed.2 y P hy
end Lauritzen
