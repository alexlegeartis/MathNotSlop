import PS.Mesh

/-! The order law of a recursive plot, by shrinking the mesh of its tail.
Each of the four independent draws has a mass 1/4 normalization. -/
noncomputable section
namespace PS
open Filter Topology Sig Cloud

def rate (u : ℝ → ℝ) (w : ℝ) := phi u / (1 - w/64)

def Tracks (u : ℝ → ℝ) (a : ℝ) (s : Sig) (d : ℕ → ℝ) (L : ℕ → Cloud Pt) :=
  (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
    ∀ n, ∃ t, Scan u (d n) a s 1 t ∧ Draw t (L n)

variable {u : ℝ → ℝ} {a w : ℝ} {s : Sig}

lemma Fit.weaken (f : Fit u 0 a s) (ha : 0 ≤ a) {d : ℝ} (hd : 0 ≤ d) : Fit u d a s := by
  refine ⟨f.built, f.width, f.area.trans ?_, f.cost.trans ?_⟩ <;> gcongr

lemma tracks_exist (p : Profile u) (ha : 0 ≤ a) (h : a ≤ 1)
    (f : Fit u 0 a s) (hb : s.b = u a) : ∃ d L, Tracks u a s d L := by
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hh (n) : ∃ L t, Scan u (d n) a s 1 t ∧ Draw t L := by
    obtain ⟨t, ht⟩ := scan_exists u s h (hd n)
    obtain ⟨_,ft,_⟩ := ht.valid p ha le_rfl (f.weaken ha (hd n).le) hb
    obtain ⟨L,hL⟩ := draw ft.built
    exact ⟨L,t,ht,hL⟩
  choose L hh using hh
  exact ⟨d,L,hd,tendsto_one_div_add_atTop_nhds_zero_nat,hh⟩

theorem scan_limit (p : Profile u) (ha : 0 ≤ a) (f : Fit u 0 a s)
    (hb : s.b = u a) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hz : Tendsto d atTop (𝓝 0))
    (t : ℕ → Sig) (ht : ∀ n, Scan u (d n) a s 1 (t n)) :
    Tendsto (fun n => (3:ℝ)/32 * (t n).value) atTop (𝓝 (phi u)) ∧
    Tendsto (fun n => (t n).boxes) atTop (𝓝 s.boxes) := by
  have hs (n) := (ht n).valid p ha le_rfl (f.weaken ha (hd n).le) hb
  have hA : Tendsto (fun n => (t n).area) atTop (𝓝 (∫ x in (0:ℝ)..1, u x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      simpa [Real.norm_eq_abs] using (hs n).2.1.area) hz
  have hC : Tendsto (fun n => (t n).cost) atTop (𝓝 (∫ x in (0:ℝ)..1, energy u x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => 36*d n) atTop (𝓝 0) by simpa using hz.const_mul 36)
    simpa [Real.norm_eq_abs] using (hs n).2.1.cost
  constructor
  · exact ((tendsto_const_nhds.add ((hA.pow 2).const_mul 8)).add hC).const_mul (3/32)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hs n).2.2.2.1) (fun n => (hs n).2.2.2.2)
    simpa using (((hz.pow 3).mul_const (1-a)).const_add s.boxes)

end PS
