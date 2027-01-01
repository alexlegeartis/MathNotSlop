import LogCDF
import EndpointProof
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
open Set Filter Real StarEndpoint
open scoped BigOperators Topology
namespace ExpStar
noncomputable section

lemma sepLog_mono {s t a:ℝ} (hs:0<s) (hst:s≤t) (ha:0<a) : MonotoneOn (sepLog s t a) (Ioc 0 a) := by
  have ht:=hs.trans_le hst
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (fun r hr=>(sepLog_deriv a hr.1 hs ht).continuousAt.continuousWithinAt)
    (f':=fun r=>K t r-(K t a/K s a)*K s r)
    (fun r hr=>(sepLog_deriv a (interior_subset hr).1 hs ht).hasDerivWithinAt) ?_
  intro r hr
  have H:r∈Ioc 0 a:=interior_subset hr
  exact (K_cut hs hst ha H.1).1 H.2
lemma sepLog_anti {s t a:ℝ} (hs:0<s) (hst:s≤t) (ha:0<a) : AntitoneOn (sepLog s t a) (Ici a) := by
  have ht:=hs.trans_le hst
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun r hr=>(sepLog_deriv a (ha.trans_le hr) hs ht).continuousAt.continuousWithinAt)
    (f':=fun r=>K t r-(K t a/K s a)*K s r)
    (fun r hr=>(sepLog_deriv a (ha.trans_le (interior_subset hr)) hs ht).hasDerivWithinAt) ?_
  intro r hr
  have H:r∈Ici a:=interior_subset hr
  exact (K_cut hs hst ha (ha.trans_le H)).2 H

lemma cdf_scaled {ι:Type*} [Fintype ι] (theta:ι→ℝ) (c t:ℝ) :
    cdf (fun i=>c*theta i) t=cdf theta (c*t) := by
  unfold cdf oneCDF
  apply Finset.prod_congr rfl
  intro i _; congr 2; ring
lemma log_cdf {ι:Type*} [Fintype ι] {lam:ι→ℝ} (hl:PositiveRates lam) {t:ℝ} (ht:0<t) :
    log (cdf lam t)=∑ i,log (oneCDF (lam i) t) := by
  unfold cdf
  exact Real.log_prod (fun i _=>(one_pos (hl i) ht).ne')

/-- Sufficient sign-separation criterion for arbitrary finite paired positive
rates. The two sets of rate intervals lie on opposite sides of a single cut. -/
theorem separated_star {ι:Type*} [Fintype ι] [Nonempty ι] {lam theta:ι→ℝ}
    (hl:PositiveRates lam) (hth:PositiveRates theta)
    (hsep:∀ c>0,∀ i j:ι,c*theta i≤lam i → lam j<c*theta j →lam i≤lam j) : Star lam theta := by
  classical
  apply (star_iff_scales hl hth).mpr
  intro c s t hc hs hst Hs
  have ht:=hs.trans_le hst
  let th:ι→ℝ:=fun i=>c*theta i
  have hth':PositiveRates th:=fun i=>mul_pos hc (hth i)
  change cdf theta (c*s)≤cdf lam s at Hs
  rw [←cdf_scaled theta c s] at Hs
  change cdf th s≤cdf lam s at Hs
  rw [←cdf_scaled theta c t]
  change cdf th t≤cdf lam t
  let P:=Finset.univ.filter (fun i:ι=>th i≤lam i)
  by_cases hP:P.Nonempty
  · let Q:=P.image lam
    have hQ:Q.Nonempty:=hP.image _
    let a:=Q.max' hQ
    have haMem:a∈Q:=Finset.max'_mem Q hQ
    obtain ⟨i,hi,hia⟩:=Finset.mem_image.mp haMem
    have ha:0<a:=hia ▸ hl i
    have haPos:∀ j:ι,th j≤lam j→lam j≤a := by
      intro j hj
      exact Finset.le_max' Q (lam j) (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩)
    have haNeg:∀ j:ι,lam j<th j→a≤lam j := by
      intro j hj
      rw [←hia]
      exact hsep c hc i j (Finset.mem_filter.mp hi).2 hj
    have hterms:∀ j:ι,sepLog s t a (th j)≤sepLog s t a (lam j) := by
      intro j
      rcases le_or_gt (th j) (lam j) with h|h
      · have ht1:=haPos j h
        exact sepLog_mono hs hst ha ⟨hth' j,h.trans ht1⟩ ⟨hl j,ht1⟩ h
      · have ha1:=haNeg j h
        exact sepLog_anti hs hst ha ha1 (ha1.trans h.le) h.le
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hterms j)
    have hd:0<K t a/K s a:=div_pos (K_pos ht ha) (K_pos hs ha)
    simp only [sepLog,Finset.sum_sub_distrib,←Finset.mul_sum,←log_cdf hl hs,←log_cdf hl ht,←log_cdf hth' hs,←log_cdf hth' ht] at H
    have Hlog:=Real.log_le_log (cdf_pos hth' hs) Hs
    apply (Real.log_le_log_iff (cdf_pos hth' ht) (cdf_pos hl ht)).mp
    nlinarith [mul_le_mul_of_nonneg_left Hlog hd.le]
  · have Hlt:∀ i:ι,lam i<th i := by
      intro i
      by_contra hn
      exact hP ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hn⟩⟩
    have H: cdf lam s<cdf th s:=by
      unfold cdf
      exact Finset.prod_lt_prod_of_nonempty (fun i _=>one_pos (hl i) hs) (fun i _=>by
        unfold oneCDF; have HH:=Real.exp_lt_exp.mpr (show -th i*s< -lam i*s by nlinarith [Hlt i]); linarith) Finset.univ_nonempty
    exact (not_le_of_gt H) Hs |>.elim

/-- Every nonempty corresponding subsystem with arbitrary independent
replications; the map from a finite index set enumerates its copies. -/
def AllSubsystems {n:ℕ} (lam theta:Fin n→ℝ) : Prop :=
  ∀ (m:ℕ),0<m → ∀ f:Fin m→Fin n, Star (fun i=>lam (f i)) (fun i=>theta (f i))

def pairIx {n:ℕ} (i:Fin n) (j:Fin 2) : Fin (n+1) := if j=0 then i.castSucc else i.succ
lemma pairIx_zero {n:ℕ} (i:Fin n) : pairIx i 0=i.castSucc:=by simp [pairIx]
lemma pairIx_one {n:ℕ} (i:Fin n) : pairIx i 1=i.succ:=by simp [pairIx]
def AdjacentSystems {n:ℕ} (lam theta:Fin (n+1)→ℝ) : Prop :=
  ∀ i:Fin n,Star (fun j=>lam (pairIx i j)) (fun j=>theta (pairIx i j))
def OrderedRatios {n:ℕ} (lam theta:Fin n→ℝ) : Prop := Monotone (fun i=>theta i/lam i)

lemma ratios_all_subsystems {n:ℕ} {lam theta:Fin n→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta)
    (hlm:Monotone lam) (hr:OrderedRatios lam theta) : AllSubsystems lam theta := by
  intro m hm f
  let : Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  apply separated_star (fun i=>hl (f i)) (fun i=>hth (f i))
  intro c hc i j hi hj
  apply hlm
  by_contra hn
  have hji:f j≤f i:=(lt_of_not_ge hn).le
  have H:=hr hji
  have h1:theta (f i)/lam (f i)≤1/c:=(div_le_div_iff₀ (hl _) hc).mpr (by nlinarith)
  have h2:1/c<theta (f j)/lam (f j):=(div_lt_div_iff₀ hc (hl _)).mpr (by nlinarith)
  exact (not_lt_of_ge (H.trans h1)) h2

/-- Adjacent two-component necessity by endpoint signs alone, without equal
sums. If the ratios were in the wrong order, a scale between the least-rate
ratio and the geometric product ratio gives a downward crossing. -/
lemma pair_ratio_necessary {lam theta:Fin 2→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta) (htheta:Monotone theta)
    (hstar:Star lam theta) : theta 0/lam 0≤theta 1/lam 1 := by
  by_contra hn
  let a:=lam 0/theta 0
  let b:=lam 1/theta 1
  have ha:0<a:=div_pos (hl 0) (hth 0)
  have hb:0<b:=div_pos (hl 1) (hth 1)
  have hab:a<b:=(div_lt_div_iff₀ (hth 0) (hth 1)).mpr (by
    have H:theta 1/lam 1<theta 0/lam 0:=lt_of_not_ge hn
    have H':theta 1*lam 0<theta 0*lam 1:=(div_lt_div_iff₀ (hl 1) (hl 0)).mp H
    nlinarith)
  let r:=Real.sqrt (a*b)
  have hr:0<r:=Real.sqrt_pos.mpr (mul_pos ha hb)
  have hr2:r^2=a*b:=Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have har:a<r:=by nlinarith [mul_lt_mul_of_pos_left hab ha]
  let c:=(a+r)/2
  have hc:0<c:=by dsimp [c]; positivity
  have hac:a<c:=by dsimp [c]; linarith
  have hcr:c<r:=by dsimp [c]; linarith
  have hprod:c^(Fintype.card (Fin 2))*ratesProd theta<ratesProd lam:=by
    have H:c^2<a*b:=by rw [←hr2]; nlinarith
    have he:a*b*(theta 0*theta 1)=lam 0*lam 1:=by dsimp [a,b]; field_simp [(hth 0).ne',(hth 1).ne']
    have hH:=mul_lt_mul_of_pos_right H (mul_pos (hth 0) (hth 1))
    rw [he] at hH
    simpa [ratesProd,Fin.prod_univ_succ] using hH
  have hgap:lam 0<c*theta 0:=(div_lt_iff₀ (hth 0)).mp hac
  obtain ⟨s,hs,_,hpos⟩:=small_pos hl hth hc (by norm_num : (0:ℝ)<1) hprod
  obtain ⟨t,hst,hneg⟩:=large_neg hl hth hc (hth 0) (fun i=>htheta (Fin.zero_le i)) 0 hgap hs.le
  exact nonstar_cross hl hth hc hs hst.le hpos.le hneg hstar

/-- The deletion-stable criterion of the note, for all n+1≥1. -/
theorem subsystem_equivalence {n:ℕ} {lam theta:Fin (n+1)→ℝ} (hl:PositiveRates lam) (hth:PositiveRates theta)
    (hlm:Monotone lam) (htm:Monotone theta) :
    (OrderedRatios lam theta↔AllSubsystems lam theta) ∧ (AllSubsystems lam theta↔AdjacentSystems lam theta) := by
  have h12:OrderedRatios lam theta→AllSubsystems lam theta:=ratios_all_subsystems hl hth hlm
  have h23:AllSubsystems lam theta→AdjacentSystems lam theta:=fun H i=>H 2 (by norm_num) (pairIx i)
  have h31:AdjacentSystems lam theta→OrderedRatios lam theta:=by
    intro H
    unfold OrderedRatios
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hmono:Monotone (fun j:Fin 2=>theta (pairIx i j)):=by
      intro j k hjk
      apply htm
      fin_cases j <;> fin_cases k <;> simp [pairIx_zero,pairIx_one] at hjk ⊢
      exact Fin.castSucc_le_succ _
    have H':=pair_ratio_necessary (fun j=>hl (pairIx i j)) (fun j=>hth (pairIx i j)) hmono (H i)
    simpa [pairIx_zero,pairIx_one] using H'
  exact ⟨⟨h12,fun H=>h31 (h23 H)⟩,⟨h23,fun H=>h12 (h31 H)⟩⟩
end
end ExpStar
