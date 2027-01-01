import Compactness
import LocallyCompactRegularLocal

open Set Metric Filter
open scoped Topology
namespace Covariogram
noncomputable section

/-- The witness set is closed: equal small covariogram neighborhoods
fix the volume and every brightness; the independently proved John
bound provides the compact body family from which we extract a witness. -/
theorem bad_closed {d : ℕ} (hd : 3≤d) (T : CompactTheory d)
    (john : ∀ K,Nonempty (JohnData T K)) (k m : ℕ) :
    IsClosed (Bad T k m) := by
  apply IsSeqClosed.isClosed
  intro Kseq K hKseq hK
  choose Hseq hH using hKseq
  have hvK : 0<volumeR (carrier K) := T.vol_pos K
  let v : ℝ := volumeR (carrier K)/2
  let V : ℝ := 2*volumeR (carrier K)
  have hv : 0<v := by unfold v; positivity
  have hV : 0<V := by unfold V; positivity
  obtain ⟨R,hR,hr⟩ := radius_exists K
  let B := kappa (d-1)*(R+1)^(d-1)
  have hB : 0<B := by unfold B; have := T.kappa_pos (d-1); positivity
  obtain ⟨R',hR',hr'⟩ := john_uniform hd T john v V B hv hV hB
  have hvol : Tendsto (fun n=>volumeR (carrier (Kseq n))) atTop (𝓝 (volumeR (carrier K))) :=
    T.vol_cont.continuousAt.tendsto.comp hK
  have hvV : ∀ᶠ n in atTop,v<volumeR (carrier (Kseq n)) ∧ volumeR (carrier (Kseq n))<V := by
    exact hvol.eventually (Ioo_mem_nhds (show v<volumeR (carrier K) by unfold v; linarith)
      (show volumeR (carrier K)<V by unfold V; linarith))
  have hnear : ∀ᶠ n in atTop,dist (Kseq n) K<1 :=
    hK.eventually (ball_mem_nhds K zero_lt_one)
  have hcomp : ∀ᶠ n in atTop,Hseq n∈{H : Body d|
    (∀ x∈carrier H,‖x‖≤R') ∧ v≤volumeR (carrier H)} := by
    filter_upwards [hvV,hnear] with n hn hn'
    have hε : 0<1/(k+1:ℝ) := by positivity
    have hg : Germ (Kseq n) (Hseq n) := ⟨_,hε,(hH n).2.1⟩
    have hvolsame : volumeR (carrier (Kseq n))=volumeR (carrier (Hseq n)) := by
      have hh := (hH n).2.1 0 (by simpa using hε)
      simpa only [covar_zero] using hh
    have hvn := hn.1.le
    have hVn := hn.2.le
    rw [hvolsame] at hvn hVn
    have hbright : ∀ u : E d, ‖u‖=1→T.brightness (Hseq n) u≤B := by
      intro u hu
      rw [← germ_brightness T hg u hu]
      exact T.brightness_bound (Kseq n) (R+1) (bounded_body_near hr hn') (by positivity) u hu
    exact ⟨hr' (Hseq n) (hH n).1 hvn hVn hbright,hvn⟩
  have hcompact := T.compact_bounded_pos R' v hv
  obtain ⟨Hlim,_,φ,hφ,hHlim⟩ := hcompact.tendsto_subseq' hcomp.frequently
  have hKlim : Tendsto (Kseq ∘ φ) atTop (𝓝 K) := hK.comp hφ.tendsto_atTop
  have hcent : centroid Hlim=0 := by
    have h1 := T.centroid_cont.continuousAt.tendsto.comp hHlim
    have h2 : Tendsto (fun n=>centroid (Hseq (φ n))) atTop (𝓝 (0:E d)) := by
      simp only [funext (fun n=>(hH (φ n)).1),tendsto_const_nhds]
    exact tendsto_nhds_unique h1 h2
  have hg (x : E d) (hx : ‖x‖<1/(k+1:ℝ)) : covar K x=covar Hlim x := by
    have h1 := (T.covar_cont x).continuousAt.tendsto.comp hKlim
    have h2 := (T.covar_cont x).continuousAt.tendsto.comp hHlim
    have he : (fun n=>covar (Kseq (φ n)) x)=(fun n=>covar (Hseq (φ n)) x) := funext (fun n=>(hH (φ n)).2.1 x hx)
    exact tendsto_nhds_unique h1 (by change Tendsto (fun n=>covar (Kseq (φ n)) x) atTop (𝓝 (covar Hlim x)); rw [he]; exact h2)
  have hc := T.center_cont.continuousAt.tendsto.comp hKlim
  have hcr := T.reflect_cont.continuousAt.tendsto.comp hc
  have h1 : 1/(m+1:ℝ)≤dist Hlim (T.center K) := by
    apply ge_of_tendsto' (hHlim.dist hc)
    exact fun n=>(hH (φ n)).2.2.1
  have h2 : 1/(m+1:ℝ)≤dist Hlim (T.reflect (T.center K)) := by
    apply ge_of_tendsto' (hHlim.dist hcr)
    exact fun n=>(hH (φ n)).2.2.2
  exact ⟨Hlim,hcent,hg,h1,h2⟩

theorem body_locallyCompact {d : ℕ} (T : CompactTheory d) :
    LocallyCompactSpace (Body d) := by
  -- A compact radius- and volume-constrained neighborhood of each body
  -- supplies local compactness by intersecting with smaller closed balls.
  constructor
  intro K U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R,hR,hr⟩ := radius_exists K
  let v := volumeR (carrier K)/2
  have hv : 0<v := half_pos (T.vol_pos K)
  let A := {H : Body d|(∀ x∈carrier H,‖x‖≤R+1) ∧ v≤volumeR (carrier H)}
  have hA : IsCompact A := T.compact_bounded_pos _ _ hv
  have hvol : {H : Body d|v<volumeR (carrier H)}∈𝓝 K :=
    T.vol_cont.continuousAt.tendsto (Ioi_mem_nhds (show v<volumeR (carrier K) by unfold v; linarith [T.vol_pos K]))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hvol
  let r := min (ε/2) (min (δ/2) (1/2))
  have hpos : 0<r := by unfold r; positivity
  let C := Metric.closedBall K r
  have hCA : C⊆A := by
    intro H hH
    have hh : dist H K≤r := hH
    have hh1 : dist H K<1 := by have := (min_le_right (ε/2) _).trans (min_le_right (δ/2) (1/2)); linarith
    have hh2 : dist H K<δ := by have := (min_le_right (ε/2) _).trans (min_le_left (δ/2) (1/2)); linarith
    exact ⟨bounded_body_near hr hh1,(hb hh2).le⟩
  refine ⟨C,closedBall_mem_nhds K hpos,?_,hA.of_isClosed_subset isClosed_closedBall hCA⟩
  intro H hH
  apply hball
  have hh : dist H K≤r := hH
  have hrε : r≤ε/2 := min_le_left _ _
  exact show dist H K<ε by linarith

end
end Covariogram
