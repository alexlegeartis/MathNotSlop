import SampleNet
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem chain_approximation {f : U E→E} (hf : Selector f) (hinj : Function.Injective f)
    (A : Arc E) (hx : ContDiff ℝ 2 (signedBase f A true))
    (hgap : ∀ t, 0<gap A.u (signedBase f A true) t)
    {ε : ℝ} (he : 0<ε)
    (net : ∀ v : U E, ∃ t∈Icc 0 A.L, ‖v.val-A.u t‖<ε/3 ∨ ‖v.val+A.u t‖<ε/3) :
    ∃ P : Chain E, ∀ u : U E, ∃ i≤P.N, ‖P.p i-f u‖≤ε := by
  let G := gap A.u (signedBase f A true)
  have hc := gap_continuous A.smooth hx
  obtain ⟨δ,hδ,hloc⟩ := local_signs hf A hx hgap
  obtain ⟨η,hη,safe⟩ := uniform_safe hf hinj A hx hδ
  obtain ⟨d,hd,hU⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (A.smooth.continuous.continuousOn : ContinuousOn A.u (Icc 0 A.L))) (ε/3) (by positivity)
  obtain ⟨t₀,ht₀,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr A.length_pos.le) hc.norm.continuousOn
  let M := |G t₀|+1
  have hM : 0<M := by positivity
  let r := min 1 (min (A.L/3) (min (δ/3) (min η (min (ε/(3*M)) (d/5)))))
  have hr : 0<r := lt_min (by norm_num) (lt_min (by linarith [A.length_pos]) (lt_min (by linarith)
    (lt_min hη (lt_min (by positivity) (by positivity)))))
  have hr1 : r≤1 := min_le_left _ _
  have hrL : r≤A.L/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r≤δ/3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrη : r≤η := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrε : r≤ε/(3*M) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrd : r≤d/5 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let s := r^2
  have hs : 0<s := by positivity
  have hsr : s≤r := by dsimp [s]; nlinarith
  have hsδ : s≤δ := hsr.trans (by linarith)
  have hsη : s≤η := hsr.trans hrη
  have hsM : s*M≤ε/3 := by
    have H := (le_div_iff₀ (show 0<3*M by positivity)).mp hrε
    have J := mul_le_mul_of_nonneg_right hsr hM.le
    linarith
  have hsroot : Real.sqrt s=r := Real.sqrt_sq hr.le
  let p (i : ℕ) (x : ℝ) := signedTrack f A (parity i) s x
  have next (i : ℕ) (t : ℝ) (ht : 0≤t) (ht' : t+5*r/2≤A.L) :
      ∃ v, t+3*r/2≤v ∧ v≤t+5*r/2 ∧ ‖p i t-p (i+1) v‖=1 := by
    have tmem : t∈Icc 0 A.L := ⟨ht,by linarith⟩
    have H1 := (hloc (parity i) t tmem (3*r/2) s (by positivity) (by linarith) hs hsδ).1 (by rw [hsroot])
    have H2 := (hloc (parity i) t tmem (5*r/2) s (by positivity) (by linarith) hs hsδ).2 (by rw [hsroot])
    let D := fun v => ‖p i t-p (i+1) v‖
    have dc : Continuous D := (continuous_const.sub (signedTrack_cont hf hx (parity (i+1)) s)).norm
    have h1 : 1<D (t+3*r/2) := by simpa [D,p,parity_succ] using H1
    have h2 : D (t+5*r/2)<1 := by simpa [D,p,parity_succ] using H2
    have H := (intermediate_value_Icc' (show t+3*r/2≤t+5*r/2 by linarith) dc.continuousOn)
      ⟨h2.le,h1.le⟩
    obtain ⟨v,hv,heq⟩ := H
    exact ⟨v,hv.1,hv.2,heq⟩
  obtain ⟨t,N,hN,h0,hend,hts,hstep⟩ := meshExists hr (show (0:ℝ)+5*r/2≤A.L by linarith)
    (fun i a b => ‖p i a-p (i+1) b‖=1) next

  have diam := sample_diameter (fun b => signedTrack f A b s) t hr
    (N:=N) (d:=δ)
    (fun i hi => ⟨(hstep i hi).1,(hstep i hi).2.2⟩)
    (fun i hi j hj H => safe _ _ _ _ (hts i) (hts j) H s hs.le hsη)
    (fun i hi h H hd' => (hloc (parity i) (t i) (hts i) h s (by linarith) hd' hs hsδ).2
      (by rw [hsroot]; exact H))
  let P : Chain E := ⟨N,fun i=>p i (t i),hN,fun i hi => (hstep i hi).2.2,diam⟩
  refine ⟨P,sample_net hf A hr hs t N hN h0 hend hts
    (fun i hi => ⟨by linarith [(hstep i hi).1],(hstep i hi).2.1⟩) ?_ ?_ net⟩
  · intro x hx' y hy' h
    have H := hU x hx' y hy' (by rw [Real.dist_eq]; linarith)
    rwa [dist_eq_norm] at H
  · intro x hx'
    have J : ‖G x‖≤‖G t₀‖ := hmax hx'
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at J
    exact (mul_le_mul_of_nonneg_left (show |G x|≤M by dsimp [M]; linarith) hs.le).trans hsM
end CW
