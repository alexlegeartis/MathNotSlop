import Mean
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

/-- At every height, a sufficiently long active prefix determines
the point to arbitrary accuracy, also at height one. -/
lemma local_prefix (s : Ht) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, (∀ i<N,h i<(s:ℝ)) ∧
      ∀ a b : Addr, (∀ i<N,a i=b i) → dist (q a s) (q b s)<ε := by
  by_cases hs : (s:ℝ)=1
  · obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h_lim (ε/2) (by linarith)
    have HN := hN N le_rfl
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (h_lt_one N).le)] at HN
    refine ⟨N,fun i hi=>hs ▸ h_lt_one i,?_⟩
    intro a b hab
    linarith [prefix_dist hab s]
  · have hh : (s:ℝ)<1 := lt_of_le_of_ne s.2.2 hs
    obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp h_lim (1-(s:ℝ)) (by linarith)
    have HK := hK K le_rfl
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (h_lt_one K).le)] at HK
    have hex : ∃ n : ℕ, (s:ℝ)≤h n := ⟨K,by linarith⟩
    let N := Nat.find hex
    have hNs : (s:ℝ)≤h N := Nat.find_spec hex
    have hNa : ∀ i<N,h i<(s:ℝ) := by
      intro i hi
      exact lt_of_not_ge (Nat.find_min hex hi)
    refine ⟨N,hNa,?_⟩
    intro a b hab
    have He : q a s=q b s := q_eq_iff.mpr ⟨rfl,fun i hi=>hab i (by
      by_contra hn
      have hh := hNs.trans (h_mono (Nat.le_of_not_gt hn))
      linarith)⟩
    rw [He,dist_self]
    exact hε

lemma prefix_radius (s : Ht) (N : ℕ) (H : ∀ i<N,h i<(s:ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ≤ε ∧ ∀ i<N,δ≤(s:ℝ)-h i := by
  cases N with
  | zero => exact ⟨ε,hε,le_rfl,by simp⟩
  | succ N =>
    refine ⟨min ε ((s:ℝ)-h N),lt_min hε (sub_pos.mpr (H N (Nat.lt_succ_self _))),min_le_left _ _,?_⟩
    intro i hi
    have Hb := h_mono (Nat.le_of_lt_succ hi)
    linarith [min_le_right ε ((s:ℝ)-h N)]

/-- A ball at the output is lifted into an arbitrary product ball.
At an equal-height input, the second elevation is raised if needed. -/
lemma lift_ball_le (a b : Addr) (s t : Ht) (hst : s≤t) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ z : D, dist z (mean (q a s) (q b t))<δ →
      ∃ x' y' : D, dist x' (q a s)<ε ∧ dist y' (q b t)<ε ∧ mean x' y'=z := by
  obtain ⟨N,HN,HP⟩ := local_prefix s (ε/2) (by linarith)
  obtain ⟨δ,hδ,hδε,hδN⟩ := prefix_radius s N HN (ε/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro z hz
  obtain ⟨d,v,rfl⟩ := q_surj z
  rw [mean_q,min_eq_left hst] at hz
  have hv : |(v:ℝ)-(s:ℝ)|<δ := lt_of_le_of_lt (height_dist (q d v) (q (avg a b) s)) hz
  have hdigits : ∀ i<N,avg a b i=d i := by
    intro i hi
    apply close_digit
    rw [dist_comm]
    exact hz.trans_le (hδN i hi)
  let a' : Addr := fun i=>if i<N then a i else Classical.choose (avgDigit_surj (b i) (d i))
  have ha' : ∀ i<N,a' i=a i := by intro i hi; simp [a',hi]
  have hav : avg a' b=d := by
    funext i
    by_cases hi : i<N
    · simpa [avg,a',hi] using hdigits i hi
    · simpa [avg,a',hi] using Classical.choose_spec (avgDigit_surj (b i) (d i))
  refine ⟨q a' v,q b (max t v),?_,?_,?_⟩
  · have H := dist_triangle (q a' v) (q a' s) (q a s)
    rw [radial_dist] at H
    linarith [HP a' a ha']
  · rw [radial_dist]
    change |max (t:ℝ) (v:ℝ)-(t:ℝ)|<ε
    have hst' : (s:ℝ)≤(t:ℝ) := hst
    rcases le_total v t with hvt|htv
    · have hvt' : (v:ℝ)≤(t:ℝ) := hvt
      rw [max_eq_left hvt',sub_self,abs_zero]
      exact hε
    · have htv' : (t:ℝ)≤(v:ℝ) := htv
      rw [max_eq_right htv',abs_of_nonneg (sub_nonneg.mpr htv')]
      linarith [(abs_lt.mp hv).2]
  · rw [mean_q,min_eq_left (le_max_right t v),hav]

lemma lift_ball (x y : D) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ z : D, dist z (mean x y)<δ →
      ∃ x' y' : D, dist x' x<ε ∧ dist y' y<ε ∧ mean x' y'=z := by
  obtain ⟨a,s,rfl⟩ := q_surj x; obtain ⟨b,t,rfl⟩ := q_surj y
  rcases le_total s t with hst|hts
  · exact lift_ball_le a b s t hst ε hε
  · obtain ⟨δ,hδ,H⟩ := lift_ball_le b a t s hts ε hε
    refine ⟨δ,hδ,fun z hz=>?_⟩
    rw [mean_comm] at hz
    obtain ⟨y',x',hy,hx,he⟩ := H z hz
    exact ⟨x',y',hx,hy,(mean_comm _ _).trans he⟩

lemma mean_open : IsOpenMap meanPair := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro z ⟨⟨x,y⟩,hxy,rfl⟩
  obtain ⟨ε,hε,H⟩ := Metric.isOpen_iff.mp hU (x,y) hxy
  obtain ⟨δ,hδ,Hδ⟩ := lift_ball x y ε hε
  refine ⟨δ,hδ,?_⟩
  intro z hz
  have hz' : dist z (mean x y)<δ := hz
  obtain ⟨x',y',hx,hy,he⟩ := Hδ z hz'
  refine ⟨(x',y'),H ?_,he⟩
  change dist (x',y') (x,y)<ε
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hx,hy⟩

#print axioms lift_ball
#print axioms mean_open
end
end ISMean
