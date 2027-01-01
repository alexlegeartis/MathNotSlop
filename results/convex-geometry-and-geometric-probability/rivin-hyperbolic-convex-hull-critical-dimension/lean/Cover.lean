import Budget
import Solid

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def planeShell {m:ℕ} (a:V m) (k:ℕ) : Set (H m) :=
  box a 0 (3*dyad k) (10*(dyad k)^2) (dyad k*(1/2)) (dyad k)
noncomputable def planeUnion {m:ℕ} (a:V m) : Set (H m) := ⋃ k,planeShell a k
def anchorPoint {m:ℕ} : Option (Fin m) → V m
  | none=>0
  | some i=>e i
noncomputable def anchorUnion (m:ℕ) : Set (H m) := ⋃ i:Option (Fin m),planeUnion (anchorPoint i)

noncomputable def isoShell {m:ℕ} (i:Fin m) (k:ℕ) : Set (H m) :=
  box 0 (e i) (10*(dyad k)^2) (10*(dyad k)^2) (dyad k*(1/2)) (dyad k)
noncomputable def isoUnion {m:ℕ} (i:Fin m) : Set (H m) := ⋃ k,isoShell i k
noncomputable def allIso (m:ℕ) : Set (H m) := ⋃ i:Fin m,isoUnion i

noncomputable def componentDepth (m n j:ℕ) : Set (H m) :=
  ⋃ w:Word m (n+2) j,box (ctr (scale m n) j w) 0 (3*width m n j)
    (10*(width m n j)^2) (width m n (j+1)) (width m n j)
noncomputable def components (m:ℕ) : Set (H m) := ⋃ n:ℕ,⋃ j:ℕ,componentDepth m n j
noncomputable def highShell (m k:ℕ) : Set (H m) := box 0 0 1 1 ((2:ℝ)^k) (2*(2:ℝ)^k)
noncomputable def highUnion (m:ℕ) : Set (H m) := ⋃ k:ℕ,highShell m k
noncomputable def fullCover (m:ℕ) : Set (H m) :=
  highUnion m ∪ (anchorUnion m ∪ (components m ∪ allIso m))

lemma dyad_heights {t:ℝ} (ht:0<t) (ht1:t≤1) :
    ∃ k:ℕ,dyad k*(1/2)≤t ∧ t≤dyad k := by
  obtain ⟨k,h1,h2⟩:=exists_nat_pow_near_of_lt_one ht ht1 (by norm_num : (0:ℝ)<1/2) (by norm_num)
  exact ⟨k,by simpa [dyad,pow_succ] using h1.le,h2⟩

lemma plane_mem {m:ℕ} {a:V m} {p:H m}
    (ht:0<p.2) (ht1:p.2≤1)
    (hx:∀ i,|p.1.1 i-a i|≤3*p.2) (hz:∀ i,|p.1.2 i|≤10*p.2^2) :
    p∈planeUnion a:=by
  obtain ⟨k,hl,hu⟩:=dyad_heights ht ht1
  apply mem_iUnion.mpr
  refine ⟨k,mem_box.mpr ⟨?_,?_,hl,hu⟩⟩
  · intro i
    exact (hx i).trans (by linarith)
  · intro i
    change |p.1.2 i-0|≤10*(dyad k)^2
    rw [sub_zero]
    exact (hz i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu _) (by norm_num))

lemma iso_mem {m:ℕ} {p:H m} {i:Fin m}
    (ht:0<p.2) (ht1:p.2≤1)
    (h:∀ j,|p.1.1 j|≤10*p.2^2 ∧ |p.1.2 j-e i j|≤10*p.2^2) :
    p∈isoUnion i:=by
  obtain ⟨k,hl,hu⟩:=dyad_heights ht ht1
  apply mem_iUnion.mpr
  refine ⟨k,mem_box.mpr ⟨?_,?_,hl,hu⟩⟩
  · intro j
    change |p.1.1 j-0|≤10*(dyad k)^2
    rw [sub_zero]
    exact ((h j).1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu _) (by norm_num))
  · intro j
    exact ((h j).2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu _) (by norm_num))

lemma comp_mem {m:ℕ} (D:Family m) {p:H m} {n:ℕ} {f:V m} (hf:f∈D.K n)
    (ht:0<p.2) (hs:p.2≤scale m n)
    (hx:∀ i,|p.1.1 i-f i|≤2*p.2) (hz:∀ i,|p.1.2 i|≤10*p.2^2) :
    p∈components m:=by
  obtain ⟨j,hl,hu⟩:=width_cover_heights ht hs
  obtain ⟨w,hw⟩:=word_cover (scale_pos m n).le (D.bounded n) (D.invariance n) j f hf
  apply mem_iUnion.mpr
  refine ⟨n,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨w,mem_box.mpr ⟨?_,?_,hl,hu⟩⟩⟩⟩
  · intro i
    calc
      _=|(p.1.1 i-f i)+(f i-ctr (scale m n) j w i)|:=by congr 1; ring
      _≤|p.1.1 i-f i|+|f i-ctr (scale m n) j w i|:=abs_add_le _ _
      _≤2*p.2+width m n j:=add_le_add (hx i) (hw i)
      _≤3*width m n j:=by linarith
  · intro i
    change |p.1.2 i-0|≤10*(width m n j)^2
    rw [sub_zero]
    exact (hz i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hu _) (by norm_num))

theorem hull_covered {m:ℕ} (D:Family m) : hull (Fset D)⊆fullCover m := by
  intro p hp
  have ht:=hp.1
  by_cases ht1:1≤p.2
  · left
    obtain ⟨k,hl,hu⟩:=exists_nat_pow_near ht1 (by norm_num : (1:ℝ)<2)
    have H:=horizontal_bound (fun _ hx i=>F_coord D hx i) hp
    apply mem_iUnion.mpr
    refine ⟨k,mem_box.mpr ⟨?_,?_,hl,?_⟩⟩
    · intro i
      change |p.1.1 i-0|≤1
      rw [sub_zero,abs_of_nonneg (H i).1.1]
      exact (H i).1.2
    · intro i
      change |p.1.2 i-0|≤1
      rw [sub_zero,abs_of_nonneg (H i).2.1]
      exact (H i).2.2
    · simpa [pow_succ,mul_comm] using hu.le
  · have ht1':p.2≤1:=by linarith
    obtain ⟨s,hs,hnear⟩:=near_ideal hp
    rcases hs with ⟨f,hf,rfl⟩|⟨i,rfl⟩
    · obtain ⟨hx,hz⟩:=plane_near hp hnear
      rcases hf with ha|hcomp
      · obtain ⟨a,ha'⟩:∃ a:Option (Fin m),f=anchorPoint a:=by
          rcases ha with rfl|⟨i,rfl⟩
          · exact ⟨none,rfl⟩
          · exact ⟨some i,rfl⟩
        subst f
        exact Or.inr (Or.inl (mem_iUnion.mpr ⟨a,plane_mem ht ht1' (fun i=>(hx i).trans (by linarith)) hz⟩))
      · obtain ⟨n,hn⟩:=mem_iUnion.mp hcomp
        by_cases hsmall:p.2≤scale m n
        · exact Or.inr (Or.inr (Or.inl (comp_mem D hn ht hsmall hx hz)))
        · have hb:=D.bounded n hn
          have H:∀ i,|p.1.1 i-(0:V m) i|≤3*p.2:=by
            intro i
            have hh:|f i|≤p.2:=by
              rw [abs_of_nonneg (hb.1 i)]
              exact (hb.2 i).trans (by linarith)
            calc
              _=|(p.1.1 i-f i)+f i|:=by congr 1; simp <;> ring
              _≤|p.1.1 i-f i|+|f i|:=abs_add_le _ _
              _≤2*p.2+p.2:=add_le_add (hx i) hh
              _=3*p.2:=by ring
          exact Or.inr (Or.inl (mem_iUnion.mpr ⟨none,plane_mem ht ht1' H hz⟩))
    · exact Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨i,iso_mem ht ht1' (isolated_near hp i hnear)⟩)))

lemma componentDepth_budget {m:ℕ} (hm:0<m) (n j:ℕ) :
    hvol m (componentDepth m n j)≤ENNReal.ofReal ((120:ℝ)^m)*(1/2:ℝ≥0∞)^n*(1/2:ℝ≥0∞)^j:=by
  unfold componentDepth
  have H:=finite_index_bound
    (fun w:Word m (n+2) j=>box (ctr (scale m n) j w) 0 (3*width m n j)
          (10*(width m n j)^2) (width m n (j+1)) (width m n j))
    (C:=ENNReal.ofReal ((120:ℝ)^m*(width m n j)^m/(dyad (n+2))^(2*m+1)))
    (by intro w; rw [width_succ]; exact plane_box_bound _ (width_pos _ _ _) (dyad_pos _) (dyad_le_one _))
  apply H.trans
  rw [←ENNReal.ofReal_natCast (Fintype.card (Word m (n+2) j)),
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←dyad_ofReal,←dyad_ofReal,
    ←ENNReal.ofReal_mul (by positivity : 0≤(120:ℝ)^m),
    ←ENNReal.ofReal_mul (mul_nonneg (by positivity : 0≤(120:ℝ)^m) (dyad_pos n).le)]
  exact ENNReal.ofReal_le_ofReal (component_budget hm n j)

lemma components_finite {m:ℕ} (hm:0<m) : hvol m (components m)<⊤:=by
  unfold components
  apply lt_of_le_of_lt (measure_iUnion_le _)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n=>measure_iUnion_le _))
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n=>ENNReal.tsum_le_tsum (componentDepth_budget hm n)))
  exact double_budget_finite _ ENNReal.ofReal_lt_top

noncomputable def planeConst (m:ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((120:ℝ)^m/(1/2:ℝ)^(2*m+1))
noncomputable def isoConst (m:ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((400:ℝ)^m/(1/2:ℝ)^(2*m+1))
lemma planeConst_finite (m:ℕ) : planeConst m<⊤:=ENNReal.ofReal_lt_top
lemma isoConst_finite (m:ℕ) : isoConst m<⊤:=ENNReal.ofReal_lt_top
lemma planeShell_budget {m:ℕ} (hm:0<m) (a:V m) (k:ℕ) :
    hvol m (planeShell a k)≤planeConst m*(1/2:ℝ≥0∞)^k:=by
  unfold planeShell planeConst
  apply (plane_box_bound a (dyad_pos k) (by norm_num) (by norm_num)).trans
  rw [←dyad_ofReal,←ENNReal.ofReal_mul (by positivity : 0≤(120:ℝ)^m/(1/2:ℝ)^(2*m+1))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _=((120:ℝ)^m/(1/2:ℝ)^(2*m+1))*(dyad k)^m:=by ring
    _≤_:=mul_le_mul_of_nonneg_left (half_pow_bound hm k) (by positivity)
lemma isoShell_budget {m:ℕ} (hm:0<m) (i:Fin m) (k:ℕ) :
    hvol m (isoShell i k) ≤ isoConst m*(1/2:ℝ≥0∞)^k:=by
  unfold isoShell isoConst
  apply (isolated_box_bound 0 (e i) (dyad_pos k) (by norm_num) (by norm_num)).trans
  rw [←dyad_ofReal,←ENNReal.ofReal_mul (by positivity : 0≤(400:ℝ)^m/(1/2:ℝ)^(2*m+1))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _=((400:ℝ)^m/(1/2:ℝ)^(2*m+1))*(dyad k)^(2*m):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (half_pow_bound2 hm k) (by positivity)

lemma anchorUnion_finite {m:ℕ} (hm:0<m) : hvol m (anchorUnion m)<⊤:=by
  unfold anchorUnion
  apply lt_of_le_of_lt (finite_index_bound (C:=∑' k:ℕ,planeConst m*(1/2:ℝ≥0∞)^k)
    _ (by intro i; unfold planeUnion; exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (planeShell_budget hm _))))
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (geo_half_finite _ (planeConst_finite _))
lemma allIso_finite {m:ℕ} (hm:0<m) : hvol m (allIso m)<⊤:=by
  unfold allIso
  apply lt_of_le_of_lt (finite_index_bound (C:=∑' k:ℕ,isoConst m*(1/2:ℝ≥0∞)^k)
    _ (by intro i; unfold isoUnion; exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (isoShell_budget hm i))))
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (geo_half_finite _ (isoConst_finite _))

lemma highShell_budget {m:ℕ} (hm:0<m) (k:ℕ) :
    hvol m (highShell m k)≤ENNReal.ofReal ((4:ℝ)^m)*(1/2:ℝ≥0∞)^k:=by
  unfold highShell
  apply (upper_box_bound (by positivity : 0<(2:ℝ)^k)).trans
  rw [←dyad_ofReal,←ENNReal.ofReal_mul (by positivity : 0≤(4:ℝ)^m)]
  apply ENNReal.ofReal_le_ofReal
  have E: ((2:ℝ)^k)⁻¹=dyad k:=by rw [←dyad_inv_eq,inv_inv]
  rw [div_eq_mul_inv,←inv_pow,E]
  exact mul_le_mul_of_nonneg_left (half_pow_bound2 hm k) (by positivity)
lemma highUnion_finite {m:ℕ} (hm:0<m) : hvol m (highUnion m)<⊤:=by
  unfold highUnion
  apply lt_of_le_of_lt (measure_iUnion_le _)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (highShell_budget hm))
  exact geo_half_finite _ ENNReal.ofReal_lt_top

theorem finite_hull {m:ℕ} (D:Family m) (hm:0<m) : hvol m (hull (Fset D))<⊤:=by
  apply lt_of_le_of_lt (measure_mono (hull_covered D))
  unfold fullCover
  apply lt_of_le_of_lt (measure_union_le _ _)
  apply ENNReal.add_lt_top.mpr
  refine ⟨highUnion_finite hm,?_⟩
  apply lt_of_le_of_lt (measure_union_le _ _)
  apply ENNReal.add_lt_top.mpr
  refine ⟨anchorUnion_finite hm,?_⟩
  apply lt_of_le_of_lt (measure_union_le _ _)
  exact ENNReal.add_lt_top.mpr ⟨components_finite hm,allIso_finite hm⟩

end RH
