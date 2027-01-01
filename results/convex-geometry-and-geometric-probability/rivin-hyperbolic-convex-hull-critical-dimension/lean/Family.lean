import Fractal

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

def startExp (m n:ℕ) : ℕ := (2*m+1)*(n+2)+n
noncomputable def scale (m n:ℕ) : ℝ := dyad (startExp m n)
noncomputable def width (m n j:ℕ) : ℝ := scale m n*(dyad (n+2))^j

lemma scale_pos (m n:ℕ) : 0<scale m n:=dyad_pos _
lemma scale_le_dyad (m n:ℕ) : scale m n≤dyad n:=dyad_antitone (by unfold startExp; omega)
lemma scale_le_one (m n:ℕ) : scale m n≤1:=(scale_le_dyad m n).trans (dyad_le_one n)
lemma width_pos (m n j:ℕ) : 0<width m n j:=mul_pos (scale_pos m n) (pow_pos (dyad_pos _) _)
lemma width_succ (m n j:ℕ) : width m n (j+1)=width m n j*dyad (n+2):=by simp [width,pow_succ,mul_assoc]
lemma width_eq (m n j:ℕ) : width m n j=dyad (startExp m n+(n+2)*j):=by simp [width,scale,dyad_add,dyad_mul]
lemma width_cover_heights {m n:ℕ} {t:ℝ} (ht:0<t) (hts:t≤scale m n) :
    ∃ j:ℕ,width m n (j+1)≤t ∧ t≤width m n j:=by
  obtain ⟨j,h1,h2⟩:=exists_nat_pow_near_of_lt_one
    (div_pos ht (scale_pos m n)) ((div_le_iff₀ (scale_pos m n)).mpr (by simpa using hts))
    (dyad_pos (n+2)) (dyad_lt_one (by omega : 0<n+2))
  refine ⟨j,?_,?_⟩
  · have H: (dyad (n+2))^(j+1)*scale m n≤t:=(le_div_iff₀ (scale_pos m n)).mp h1.le
    simpa [width,mul_comm] using H
  · have H: t≤(dyad (n+2))^j*scale m n:=(div_le_iff₀ (scale_pos m n)).mp h2
    simpa [width,mul_comm] using H

structure Family (m:ℕ) where
  K : ℕ → Set (V m)
  compact : ∀ n,IsCompact (K n)
  bounded : ∀ n,K n⊆unitCell (scale m n)
  invariance : ∀ n,K n=(⋃ d:Digit m (n+2),phi (scale m n) d '' K n)
  dimension : ∀ n,HasDim (K n) (dimVal m (n+2))

theorem family_exists (I:HutchinsonInput) {m:ℕ} (hm:0<m) : Nonempty (Family m) := by
  classical
  have E:∀ n:ℕ,∃ K:Set (V m),IsCompact K ∧ K.Nonempty ∧ K⊆unitCell (scale m n) ∧
    K=(⋃ d:Digit m (n+2),phi (scale m n) d '' K) ∧ HasDim K (dimVal m (n+2)) :=
      fun n=>fractal_exists I m (n+2) (scale m n) hm (by omega) (scale_pos _ _)
  choose K hkc hkn hkb hki hkd using E
  exact ⟨⟨K,hkc,hkb,hki,hkd⟩⟩

def anchors (m:ℕ) : Set (V m) := insert 0 (Set.range e)
def Fset {m:ℕ} (D:Family m) : Set (V m) := anchors m ∪ ⋃ n,D.K n

lemma anchor_finite (m:ℕ) : (anchors m).Finite := (Set.finite_range e).insert _
lemma anchor_zero {m:ℕ} : (0:V m)∈anchors m:=by simp [anchors]
lemma anchor_e {m:ℕ} (i:Fin m) : e i∈anchors m:=by exact Or.inr ⟨i,rfl⟩
lemma anchor_coord {m:ℕ} {x:V m} (h:x∈anchors m) (i:Fin m) : 0≤x i ∧ x i≤1:=by
  rcases h with rfl|⟨j,rfl⟩
  · simp
  · unfold e
    split <;> norm_num

lemma F_coord {m:ℕ} (D:Family m) {x:V m} (hx:x∈Fset D) (i:Fin m) :
    0≤x i ∧ x i≤1:=by
  rcases hx with h|h
  · exact anchor_coord h i
  · obtain ⟨n,hn⟩:=mem_iUnion.mp h
    have H:=D.bounded n hn
    exact ⟨H.1 i,(H.2 i).trans (scale_le_one m n)⟩

lemma F_zero {m:ℕ} (D:Family m) : (0:V m)∈Fset D:=Or.inl anchor_zero
lemma F_e {m:ℕ} (D:Family m) (i:Fin m) : e i∈Fset D:=Or.inl (anchor_e i)
lemma F_subset_unit {m:ℕ} (D:Family m) : Fset D⊆unitCell 1 :=
  fun x hx=>⟨fun i=>(F_coord D hx i).1,fun i=>(F_coord D hx i).2⟩

lemma compact_cell {m:ℕ} (a:ℝ) : IsCompact (unitCell (m:=m) a) := by
  unfold unitCell
  rw [←Set.pi_univ_Icc]
  exact isCompact_univ_pi (fun i=>isCompact_Icc)

/-- A union of shrinking compact components plus its limit point is
    compact. Its exact closed-set representation also includes the
    finite anchors. -/
theorem F_compact {m:ℕ} (D:Family m) : IsCompact (Fset D) := by
  classical
  let C:ℕ→Set (V m):=fun N=> (anchors m ∪ (⋃ n∈Finset.range N,D.K n)) ∪ unitCell (dyad N)
  have hc:∀ N,IsCompact (C N):=by
    intro N
    exact ((anchor_finite m).isCompact.union ((Finset.range N).isCompact_biUnion (fun n _=>D.compact n))).union (compact_cell _)
  have E:Fset D=⋂ N,C N:=by
    ext x
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro N
      rcases hx with ha|hK
      · exact Or.inl (Or.inl ha)
      · obtain ⟨n,hn⟩:=mem_iUnion.mp hK
        by_cases h:n<N
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr h,hn⟩⟩))
        · right
          have H:=D.bounded n hn
          refine ⟨H.1,fun i=>(H.2 i).trans ((scale_le_dyad m n).trans (dyad_antitone (by omega)))⟩
    · intro hx
      by_contra hn
      have hzero:x≠0:=fun he=>hn (he ▸ F_zero D)
      obtain ⟨i,hi⟩:∃ i,x i≠0:=by by_contra! h; exact hzero (funext h)
      have hpos : 0 < |x i| :=abs_pos.mpr hi
      obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one hpos (by norm_num : (1/2:ℝ)<1)
      have H:=mem_iInter.mp hx N
      rcases H with (ha|hk)|ht
      · exact hn (Or.inl ha)
      · obtain ⟨n,hn'⟩:=mem_iUnion.mp hk
        obtain ⟨_,hn''⟩:=mem_iUnion.mp hn'
        exact hn (Or.inr (mem_iUnion.mpr ⟨n,hn''⟩))
      · have h0:0≤x i:=ht.1 i
        have hle:x i≤dyad N:=ht.2 i
        rw [abs_of_nonneg h0] at hN
        exact (not_lt_of_ge hle) hN
  rw [E]
  exact (hc 0).of_isClosed_subset (isClosed_iInter (fun n=>(hc n).isClosed)) (iInter_subset C 0)

lemma dimVal_lt {m:ℕ} (hm:0<m) (n:ℕ) : dimVal m (n+2)<(m:ℝ):=by
  unfold dimVal
  have H:0<(m:ℝ):=by exact_mod_cast hm
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith
lemma dimVal_approach {m:ℕ} {s:ℝ} (hs:s<(m:ℝ)) :
    ∃ n:ℕ,s<dimVal m (n+2):=by
  have hpos:0<(m:ℝ)-s:=sub_pos.mpr hs
  obtain ⟨n,hn⟩:=exists_nat_gt ((m:ℝ)/((m:ℝ)-s))
  have H:= (div_lt_iff₀ hpos).mp hn
  refine ⟨n,?_⟩
  unfold dimVal
  apply (lt_div_iff₀ (by positivity)).mpr
  push_cast
  nlinarith

theorem F_dimension {m:ℕ} (D:Family m) (hm:0<m) : HasDim (Fset D) (m:ℝ) := by
  constructor
  · intro s hs hsm
    obtain ⟨n,hn⟩:=dimVal_approach hsm
    have H:= (D.dimension n).1 s hs hn
    have incl:D.K n⊆Fset D:=fun x hx=>Or.inr (mem_iUnion.mpr ⟨n,hx⟩)
    have Hm:=measure_mono (μ:=Measure.hausdorffMeasure s) incl
    rw [H] at Hm
    exact top_le_iff.mp Hm
  · intro s hs
    have hs0:0<s:=by exact (by positivity : 0<(m:ℝ)).trans hs
    letI := Measure.nullSingletonClass_hausdorff (V m) hs0
    have hA:= (anchor_finite m).countable.measure_zero (Measure.hausdorffMeasure s)
    have hK: (Measure.hausdorffMeasure s) (⋃ n,D.K n)=0:=
      measure_iUnion_null (fun n=>(D.dimension n).2 s ((dimVal_lt hm n).trans hs))
    unfold Fset
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hA,hK,zero_add]))

theorem finiteIdeal_compact {m:ℕ} (D:Family m) : IsCompact (finiteIdeal (Fset D)) :=
  ((F_compact D).image (continuous_id.prodMk continuous_const)).union ((Set.finite_range normal).isCompact)

lemma isometry_base (m:ℕ) : Isometry (base (m:=m)):=by
  apply Isometry.of_dist_eq
  intro x y
  simp [base,Prod.dist_eq,max_eq_left,dist_nonneg]

theorem finiteIdeal_dimension {m:ℕ} (D:Family m) (hm:0<m) :
    HasDim (finiteIdeal (Fset D)) (m:ℝ) := by
  have HD:=F_dimension D hm
  constructor
  · intro s hs hsm
    have HH:Measure.hausdorffMeasure s (base '' Fset D)=⊤:=by
      rw [(isometry_base m).hausdorffMeasure_image (Or.inl hs.le),HD.1 s hs hsm]
    have H:=measure_mono (μ:=Measure.hausdorffMeasure s) (show base '' Fset D⊆finiteIdeal (Fset D) from subset_union_left)
    rw [HH] at H
    exact top_le_iff.mp H
  · intro s hs
    have hs0:0<s:=(by positivity : 0<(m:ℝ)).trans hs
    have HH:Measure.hausdorffMeasure s (base '' Fset D)=0:=by
      rw [(isometry_base m).hausdorffMeasure_image (Or.inl hs0.le),HD.2 s hs]
    letI:=Measure.nullSingletonClass_hausdorff (X m) hs0
    have H:Measure.hausdorffMeasure s (Set.range (normal (m:=m)))=0:=
      (Set.finite_range _).countable.measure_zero _
    unfold finiteIdeal
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [HH,H,zero_add]))

end RH
