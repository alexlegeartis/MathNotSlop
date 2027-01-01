import HardyBound
open scoped ENNReal
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

def Normalized (p : ℝ≥0∞) (W f : ℝ → ℝ) : Prop :=
  LocAC f ∧ MemLp (wn W (deriv f)) p volume ∧ pw p W (deriv f)≤1

theorem normalized_approx (rellich : CompactCutoffInput)
    {p : ℝ≥0∞} (hp : 1≤p) {W : ℝ → ℝ} (hWc : Continuous W)
    (hWp : ∀ x, 0<W x) (hWm : MemLp W p volume)
    {C : ℝ} (hC : 0≤C) (hH : Hardy p W C) (hD : CompactDensity p W)
    (R ε : ℝ) (hε : 0<ε) :
    ∃ d : ℕ, ∀ f : ℝ → ℝ, Normalized p W f →
      ∃ P : Polynomial ℝ, P.natDegree≤d ∧
        MemLp (wn W (fun x => f x-P.eval x)) p volume ∧
        pw p W (fun x => f x-P.eval x) ≤ ε+ptail p W f R := by
  classical
  let s : Set (ℝ → ℝ) := {f | Normalized p W f ∧ ptail p W f R≤C}
  let B₀ := C+(2*C/(pn p (volume.restrict (ptailset R)) W))*pn p volume W
  let B := max B₀ 1
  have hb : ∀ f ∈ s, LocAC f ∧ MemLp (wn W f) p volume ∧
      MemLp (wn W (deriv f)) p volume ∧ pw p W f≤B ∧ pw p W (deriv f)≤B := by
    intro f hf
    rcases hf with ⟨⟨ha,hm,hn⟩,ht⟩
    obtain ⟨hHm,hh⟩ := hH f ha hm
    have hh' : pw p W (fun x => f x-f 0)≤C := le_trans hh (by
      nlinarith [mul_le_mul_of_nonneg_left hn hC])
    refine ⟨ha,weighted_mem p hWm hHm,hm,?_,hn.trans (le_max_right _ _)⟩
    exact (weighted_bound hp hWm hWp hHm hh' ht).trans (le_max_left _ _)
  obtain ⟨n,u,hu,hnet⟩ := rellich p W (cut R) s B hp hWc hWp (cut_cont R) (cut_compact R) hb (ε/2) (by linarith)
  have hc : ∀ i, Continuous (fun x => cut R x*u i x) := fun i =>
    (cut_cont R).mul (hb _ (hu i)).1.cont
  have hs : ∀ i, HasCompactSupport (fun x => cut R x*u i x) := by
    intro i
    apply HasCompactSupport.of_support_subset_isCompact (cut_compact R)
    intro x hx
    apply subset_closure
    change cut R x ≠ 0
    intro he
    exact hx (by simp [he])
  have hex : ∀ i, ∃ P : Polynomial ℝ,
      MemLp (wn W (fun x => cut R x*u i x-P.eval x)) p volume ∧
      pw p W (fun x => cut R x*u i x-P.eval x)<ε/2 :=
    fun i => hD _ (hc i) (hs i) (ε/2) (by linarith)
  choose P hP using hex
  refine ⟨Finset.univ.sup (fun i => (P i).natDegree),?_⟩
  intro f hf
  obtain ⟨hHm,hh⟩ := hH f hf.1 hf.2.1
  have hh' : pw p W (fun x => f x-f 0)≤C := le_trans hh
    (by nlinarith [mul_le_mul_of_nonneg_left hf.2.2 hC])
  by_cases ht : ptail p W f R≤C
  · have hfs : f ∈ s := ⟨hf,ht⟩
    obtain ⟨i,hi⟩ := hnet f hfs
    have hfm := (hb _ hfs).2.1
    have hum := (hb _ (hu i)).2.1
    have hfc := hf.1.cont
    have huc := (hb _ (hu i)).1.cont
    have hdiffm : MemLp (wn W (fun x => f x-u i x)) p volume := by
      convert hfm.sub hum using 1
      ext x; simp [wn]; ring
    have hdiff : MemLp (wn W (fun x => cut R x*(f x-u i x))) p volume :=
      cutoff_mem hWc (hfc.sub huc) hdiffm R
    obtain ⟨htm,htt⟩ := cutoff_tail hfm hWc hfc R
    obtain ⟨hm,hb'⟩ := weighted_triangle3 hp htm hdiff (hP i).1
    have he : (fun x => (1-cut R x)*f x+cut R x*(f x-u i x)+(cut R x*u i x-(P i).eval x)) =
        fun x => f x-(P i).eval x := by ext x; ring
    rw [he] at hm hb'
    refine ⟨P i, Finset.le_sup (f:=fun i => (P i).natDegree) (Finset.mem_univ i),hm,?_⟩
    linarith [hi,(hP i).2,htt]
  · refine ⟨Polynomial.C (f 0),by simp,by simpa only [Polynomial.eval_C] using hHm,?_⟩
    simp only [Polynomial.eval_C]
    linarith [hh',lt_of_not_ge ht]

theorem generalized_approx (rellich : CompactCutoffInput)
    {p : ℝ≥0∞} (hp : 1≤p) {W : ℝ → ℝ} (hWc : Continuous W)
    (hWp : ∀ x, 0<W x) (hWm : MemLp W p volume)
    {C : ℝ} (hC : 0≤C) (hH : Hardy p W C) (hD : CompactDensity p W)
    (R ε : ℝ) (hε : 0<ε) :
    ∃ d : ℕ, ∀ f : ℝ → ℝ, LocAC f → MemLp (wn W (deriv f)) p volume →
      ∃ P : Polynomial ℝ, P.natDegree≤d ∧
        MemLp (wn W (fun x => f x-P.eval x)) p volume ∧
        pw p W (fun x => f x-P.eval x) ≤ ε*pw p W (deriv f)+ptail p W f R := by
  obtain ⟨d,h⟩ := normalized_approx rellich hp hWc hWp hWm hC hH hD R ε hε
  refine ⟨d,?_⟩
  intro f hfa hfm
  let b := pw p W (deriv f)
  have hb : 0≤b := pn_nonneg ..
  by_cases h0 : b=0
  · obtain ⟨hm,hh⟩ := hH f hfa hfm
    refine ⟨Polynomial.C (f 0),by simp,by simpa only [Polynomial.eval_C] using hm,?_⟩
    simp only [Polynomial.eval_C]
    change pw p W (fun x => f x-f 0)≤ε*b+_
    rw [h0,mul_zero,zero_add]
    change pw p W (fun x => f x-f 0)≤C*b at hh
    rw [h0,mul_zero] at hh
    exact hh.trans (pn_nonneg ..)
  · have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm h0)
    let g : ℝ → ℝ := fun x => b⁻¹*f x
    have hg : LocAC g := hfa.scale _
    have hgd : wn W (deriv g) = fun x => b⁻¹*wn W (deriv f) x := by
      unfold g
      rw [deriv_const_mul_field']
      ext x
      simp [wn]; ring
    have hgm : MemLp (wn W (deriv g)) p volume := by rw [hgd]; exact hfm.const_smul (b⁻¹)
    have hgn : pw p W (deriv g)=1 := by
      unfold pw
      rw [hgd,pn_scale,abs_of_pos (inv_pos.mpr hb')]
      exact inv_mul_cancel₀ h0
    obtain ⟨P,hPd,hPm,hP⟩ := h g ⟨hg,hgm,hgn.le⟩
    have htail : ptail p W g R=b⁻¹*ptail p W f R := by
      have he : wn W g = fun x => b⁻¹*wn W f x := by ext x; simp [g,wn]; ring
      unfold ptail
      rw [he,pn_scale,abs_of_pos (inv_pos.mpr hb')]
    have he : wn W (fun x => f x-(Polynomial.C b*P).eval x) =
        fun x => b*wn W (fun x => g x-P.eval x) x := by
      ext x
      simp [g,wn,Polynomial.eval_mul,Polynomial.eval_C]
      field_simp
      <;> ring
    refine ⟨Polynomial.C b*P,?_,?_,?_⟩
    · exact (Polynomial.natDegree_mul_le.trans (by simpa using hPd))
    · rw [he]; exact hPm.const_smul b
    · change pw p W _ ≤ ε*b+ptail p W f R
      unfold pw
      rw [he,pn_scale,abs_of_pos hb']
      rw [htail] at hP
      have hmul := mul_le_mul_of_nonneg_left hP hb
      have haux : b * (ε+b⁻¹*ptail p W f R)=ε*b+ptail p W f R := by
        field_simp
        <;> ring
      change b * pn p volume _ ≤ _ at hmul
      rwa [haux] at hmul

end
end Jackson
