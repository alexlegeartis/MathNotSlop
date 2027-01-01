import Limits
import LargeBarrier
import SmoothLimit
import StrictBody
import Kernel
import Robust
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

lemma L_same (σ s:ℝ) : Llim σ s=L σ s := rfl

/-- Full construction in every coordinate dimension n+3. -/
theorem counterexample (hp:PrekopaInput) (n:ℕ) :
  ∃ (K:Set (X n)) (a b δ₀ σ:ℝ), Body K ∧ StrictConvex ℝ K ∧ Curved K ∧ 0<a ∧ 0<b ∧ 0<δ₀ ∧ δ₀<σ ∧
    (∀ r, AnalyticAt ℝ (kernel a b δ₀ σ) r) ∧ (∀ r,0<kernel a b δ₀ σ r) ∧
    StrictAntiOn (kernel a b δ₀ σ) (Ioi 0) ∧
    StrictMonoOn (fun r=>deriv (kernel a b δ₀ σ) r/r) (Ioi 0) ∧
    (∃ M:ℝ,0<M ∧ ∀ r∈Ioo (0:ℝ) 1, |kernel a b δ₀ σ r|≤M ∧ |deriv (kernel a b δ₀ σ) r|≤M) ∧
    ∃ x y:X n, x≠y ∧ (∀ u,radialPotential K (kernel a b δ₀ σ) u ≤ radialPotential K (kernel a b δ₀ σ) x) ∧
      (∀ u,radialPotential K (kernel a b δ₀ σ) u ≤ radialPotential K (kernel a b δ₀ σ) y) := by
  obtain ⟨r,hr,γ,hγ,hincr,hcv⟩:=largeBarrier
  have hLbd (s:ℝ) (hs:s∈I) : 0≤L (1/4) s ∧ L (1/4) s≤1 := ⟨Llim_nonneg _ _,Llim_le_one⟩
  obtain ⟨ε,hε,hexc⟩:=robustExchange hr hγ hincr hcv hLbd
  let σ:ℝ:=1/4
  have hσ:0<σ := by norm_num [σ]
  have he2:0<ε/2 := by positivity
  have hr6:0<r/6 := by linarith [hr.1]
  have hr5:5*r/6<1 := by linarith [hr.2]
  have H := (upper_eventual he2).and ((lower_eventual hr6 hr5 he2).and ((Lh_eventual σ he2).and (δ_lim.eventually (eventually_lt_nhds hσ))))
  obtain ⟨k,hu,hl,hT,hδσ⟩ := H.exists
  let w:=h k
  let e:=η k
  let K0:=wedge n w e
  let sn:=smallNorm n k
  let ln:=largeNorm n σ k
  have hspos:0<sn := smallNorm_pos n k
  have hlpos:0<ln := largeNorm_pos n k σ
  have hw:0<w := h_pos k
  have he:0<e := η_pos k
  have hd:0<δ k := δ_pos k
  have Hm := (smooth_center_eventually (n:=n) hw he).and ((missing_lim n hw he).eventually
    (eventually_lt_nhds (show (0:ℝ)<min (sn*(ε/2)) (ln*(ε/2)) by positivity)))
  obtain ⟨j,hc,hmiss⟩:=Hm.exists
  let K:=smoothBody n w e (m j)
  have hK:Body K := smooth_body hw he (m_pos j) hc
  have hcur:Curved K := smooth_regular (m_pos j) hc
  have hsym:Sym K := smooth_sym n w e (m j)
  have hsl:Slab K := smooth_slab n (m_pos j)
  let S' : ℝ→ℝ := fun s=>potential K (δ k) (axis n s)/sn
  let T' : ℝ→ℝ := fun s=>potential K σ (axis n s)/ln
  have hScont:Continuous S' := ((pot_cont hK.1 (δ k)).comp (by unfold axis; fun_prop)).div_const _
  have hTcont:Continuous T' := ((pot_cont hK.1 σ).comp (by unfold axis; fun_prop)).div_const _
  have hSpert (s:ℝ) : 0≤S k s-S' s ∧ S k s-S' s≤ε/2 := by
    rw [← S_actual n k s]
    change 0 ≤ potential K0 (δ k) (axis n s)/sn - potential K (δ k) (axis n s)/sn ∧ _
    rw [← sub_div]
    have hb := perturb_bound hw he j (δ k) (axis n s)
    exact ⟨div_nonneg hb.1 hspos.le,(div_le_iff₀ hspos).2 (hb.2.trans (by linarith [lt_of_lt_of_le hmiss (min_le_left _ _)]))⟩
  have hTpert (s:ℝ) : 0≤Lh σ k s-T' s ∧ Lh σ k s-T' s≤ε/2 := by
    rw [← Lh_actual n k σ s]
    change 0 ≤ potential K0 σ (axis n s)/ln - potential K σ (axis n s)/ln ∧ _
    rw [← sub_div]
    have hb := perturb_bound hw he j σ (axis n s)
    exact ⟨div_nonneg hb.1 hlpos.le,(div_le_iff₀ hlpos).2 (hb.2.trans (by linarith [lt_of_lt_of_le hmiss (min_le_right _ _)]))⟩
  have hSupper (s:ℝ) (hs:s∈I) : S' s≤f s+ε := by linarith [hu s hs,(hSpert s).1]
  have hSlower (s:ℝ) (hs:s∈Icc (r/6) (5*r/6)) : f s-ε≤S' s := by linarith [hl s hs,(hSpert s).2]
  have hTclose (s:ℝ) (hs:s∈I) : |T' s-L σ s|≤ε := by
    rw [← L_same]
    apply abs_le.mpr
    have H:=abs_le.mp (hT s)
    exact ⟨by linarith [(hTpert s).2,H.1],by linarith [(hTpert s).1,H.2]⟩
  obtain ⟨lam,hlam,s,hs,t,ht,hne,hsm,htm⟩:=hexc S' T' hScont hTcont hSupper hSlower hTclose
  let a:=lam/sn
  let b:=1/ln
  have hap:0<a := div_pos hlam.1 hspos
  have hbp:0<b := one_div_pos.mpr hlpos
  have heval (q:ℝ) : radialPotential K (kernel a b (δ k) σ) (axis n q)=lam*S' q+T' q := by
    rw [radial_actual hK.1]
    unfold a b S' T'
    ring
  have dom (u:X n) : radialPotential K (kernel a b (δ k) σ) u≤radialPotential K (kernel a b (δ k) σ) (axis n (clip u.1)) := by
    rw [radial_actual hK.1,radial_actual hK.1]
    exact add_le_add (mul_le_mul_of_nonneg_left (full_dom hp hK hsym hsl hd u) hap.le)
      (mul_le_mul_of_nonneg_left (full_dom hp hK hsym hsl hσ u) hbp.le)
  refine ⟨K,a,b,δ k,σ,hK,smooth_strict_convex n w e (m_pos j),hcur,hap,hbp,hd,hδσ,kernel_analytic _ _ _ _,kernel_pos hap hbp _ _,
    kernel_strict_anti hap hbp hd hσ,kernel_ratio_strict hap hbp hd hσ,kernel_nearzero hap hbp hd hσ,
    axis n s,axis n t,?_,?_,?_⟩
  · intro H; exact hne (congrArg Prod.fst H)
  · intro u; apply (dom u).trans; rw [heval,heval]; exact hsm (clip u.1) (clip_mem _)
  · intro u; apply (dom u).trans; rw [heval,heval]; exact htm (clip u.1) (clip_mem _)
end
end Sakata
