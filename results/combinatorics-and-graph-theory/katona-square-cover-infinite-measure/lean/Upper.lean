import Geometry
import Square
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Katona
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
open Classical
theorem cyl_closed n a : IsClosed (cyl n a) := by
  rw [show cyl n a = ⋂ i : Fin n, (fun x : Ω => x i.val) ⁻¹' {a i} by ext x; simp [cyl]]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.val)
theorem shift_image_eq (r : ℕ) (g : G r) (S : Set Ω) :
    shift r g '' S = (shift r g⁻¹) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change shift r g⁻¹ (shift r g y) ∈ S
    rwa [shift_inv]
  · intro hx
    refine ⟨shift r g⁻¹ x,hx,?_⟩
    simpa using shift_inv r g⁻¹ x
theorem shift_image_mass (r : ℕ) (g : G r) {S : Set Ω} (hS : MeasurableSet S) :
    pi (shift r g '' S) = pi S := by
  rw [shift_image_eq]
  exact (shift_mp r g⁻¹).measure_preimage hS.nullMeasurableSet
variable (r : ℕ → ℕ) (K : ℕ → Set Ω) (p : ℕ → ℝ≥0∞)
abbrev Ix (j n : ℕ) := Gen (r j) × (Fin n → Bool)
def localCell (j n : ℕ) (a : Ix r j n) : Set Ω :=
  K j ∩ (cyl n a.2 ∪ shift (r j) (gen (r j) a.1) '' cyl n a.2)
theorem localCell_compact (hk : ∀ j, IsCompact (K j)) j n (a : Ix r j n) :
    IsCompact (localCell r K j n a) :=
  (hk j).inter_right (((cyl_closed n a.2).union
    (((cyl_closed n a.2).isCompact.image (shift_cont _ _)).isClosed)))
theorem localCell_mass j n (a : Ix r j n) : pi (localCell r K j n a) ≤ 2*(1/2:ℝ≥0∞)^n := calc
  _ ≤ pi (cyl n a.2 ∪ shift (r j) (gen (r j) a.1) '' cyl n a.2) :=
    measure_mono inter_subset_right
  _ ≤ pi (cyl n a.2) + pi (shift (r j) (gen (r j) a.1) '' cyl n a.2) := measure_union_le _ _
  _ = _ := by rw [shift_image_mass _ _ (cyl_meas _ _),cyl_mass,two_mul]
def cell (j n : ℕ) (a : Ix r j n) : Set (X K) :=
  lift K j '' localCell r K j n a
theorem cell_compact (hk : ∀ j, IsCompact (K j)) j n a :
    IsCompact (cell r K j n a) :=
  (localCell_compact r K hk j n a).image_of_continuousOn
    ((lift_ct K j).mono inter_subset_left)
theorem cell_cover j n {x y : Ω} (h : (x,y) ∈ localRel (r j) (K j)) :
    ∃ a : Ix r j n, lift K j x ∈ cell r K j n a ∧ lift K j y ∈ cell r K j n a := by
  obtain ⟨hx,hy,s,hs⟩ := h
  let a : Fin n → Bool := fun i => x i.val
  have ha : x ∈ cyl n a := fun _ => rfl
  exact ⟨(s,a),⟨x,⟨hx,Or.inl ha⟩,rfl⟩,⟨y,⟨hy,Or.inr ⟨x,ha,hs⟩⟩,rfl⟩⟩
def v (j n : ℕ) : ℝ≥0∞ := (p j / pi (K j)) * 2 * (1/2:ℝ≥0∞)^n
def budget (j : ℕ) : ℝ≥0∞ := (Fintype.card (Gen (r j)) : ℝ≥0∞) * ((p j / pi (K j))*2)
theorem cell_bound (hk : ∀ j, IsCompact (K j)) j n a :
    mix K pi p (cell r K j n a) ≤ v K p j n := by
  rw [cell,mix_image K pi p (fun j => (hk j).isClosed.measurableSet) j (C:=localCell r K j n a) inter_subset_left (localCell_compact r K hk j n a),v,mul_assoc]
  gcongr
  exact localCell_mass r K j n a
theorem cells_budget (hk : ∀ j, IsCompact (K j)) j n :
    ∑' a : Ix r j n, mix K pi p (cell r K j n a) ≤ budget r K p j := by
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _a : Ix r j n, v K p j n := Finset.sum_le_sum fun a _ => cell_bound r K p hk j n a
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,
        Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,v,budget]
      have h : (2:ℝ≥0∞)^n * (1/2:ℝ≥0∞)^n = 1 := by
        rw [← mul_pow,one_div,ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp),one_pow]
      rw [show (((r j+1 : ℕ):ℝ≥0∞)*2 * (2:ℝ≥0∞)^n) *
          ((p j / pi (K j))*2*(1/2:ℝ≥0∞)^n) =
          ((((r j+1 : ℕ):ℝ≥0∞)*2) * ((p j / pi (K j))*2)) *
          ((2:ℝ≥0∞)^n*(1/2:ℝ≥0∞)^n) by ac_rfl,h,mul_one]
theorem choose_n (hk : ∀ j, IsCompact (K j))
    (hq : ∀ j, pi (K j) ≠ 0) (hp : ∀ j, p j ≠ ∞)
    {α : ℝ} (ha : 1 < α) {ρ δ : ℝ≥0∞} (hρ : 0 < ρ) (hd : 0 < δ) (j : ℕ) :
    ∃ n, (∀ a : Ix r j n, mix K pi p (cell r K j n a) ≤ ρ) ∧
      (∑' a : Ix r j n,(mix K pi p (cell r K j n a))^α) ≤ δ := by
  have hc : p j / pi (K j) * 2 ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (hp j) (hq j)) (by norm_num)
  have ht : Tendsto (v K p j) atTop (𝓝 0) := by
    unfold v
    convert ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (1/2:ℝ≥0∞) < 1 by norm_num)) (Or.inr hc) using 1
    simp
  have hb : budget r K p j ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc
  have hh : Tendsto (fun n => budget r K p j * (v K p j n)^(α-1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hb (by linarith)).comp ht
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (gt_mem_nhds hρ)).and
    (hh.eventually (gt_mem_nhds hd))).exists
  refine ⟨n,fun a => (cell_bound r K p hk j n a).trans hn.le,?_⟩
  exact (cost_bound (fun a : Ix r j n => mix K pi p (cell r K j n a)) ha
    (cell_bound r K p hk j n) (cells_budget r K p hk j n)).trans (by simpa [mul_comm] using hn'.le)
theorem upper (hk : ∀ j, IsCompact (K j)) (hq : ∀ j, pi (K j) ≠ 0)
    (hp : ∀ j, p j ≠ ∞) {α : ℝ} (ha : 1 < α) :
    lam (mix K pi p) (edges r K) α = 0 := by
  apply lam_zero
  intro ρ hρ δ hd
  let δj : ℕ → ℝ≥0∞ := fun j => δ * (1/2:ℝ≥0∞)^(j+1)
  have hδ j : 0 < δj j := by
    unfold δj
    exact ENNReal.mul_pos hd.ne' (ENNReal.pow_ne_zero (ENNReal.div_pos (by norm_num) (by simp)).ne' _)
  choose n hn hc using fun j => choose_n r K p hk hq hp ha hρ (hδ j) j
  let I := Unit ⊕ (Σ j : ℕ, Ix r j (n j))
  let A : I → Set (X K) := Sum.elim (fun _ => {tip K}) (fun z => cell r K z.1 (n z.1) z.2)
  have hA (i : I) : MeasurableSet (A i) := by
    cases i with
    | inl u => exact measurableSet_singleton _
    | inr z => exact (cell_compact r K hk _ _ _).isClosed.measurableSet
  have ht : mix K pi p {tip K} = 0 := mix_null K pi p (fun j => (hk j).isClosed.measurableSet) _
  let C : Cover (mix K pi p) (edges r K) ρ :=
    { I:= I, cnt:= inferInstance, A:= A, B:= A, ma:= hA, mb:= hA, sq:=fun _ => rfl,
      small:=by
        intro i; cases i with
        | inl u => change mix K pi p {tip K} ≤ ρ; rw [ht]; exact zero_le
        | inr z => exact hn z.1 z.2,
      covers:=by
        rintro ⟨x,y⟩ H
        rcases edge_cases r K H with ⟨rfl,rfl⟩|⟨j,x,y,hl,rfl,rfl⟩
        · exact mem_iUnion.mpr ⟨Sum.inl (),by simp [A]⟩
        · obtain ⟨a,ha,hb⟩ := cell_cover r K j (n j) hl
          exact mem_iUnion.mpr ⟨Sum.inr ⟨j,a⟩,ha,hb⟩ }
  refine ⟨C,?_⟩
  change (∑' i : I, (mix K pi p (A i))^α) ≤ δ
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have h0 : (∑' i : Unit, (mix K pi p (A (Sum.inl i)))^α) = 0 := by
    simp [A,ht,ENNReal.zero_rpow_of_pos (show 0<α by linarith)]
  rw [h0,zero_add,ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' j, δj j := ENNReal.tsum_le_tsum hc
    _ = δ := by
      simp only [δj,ENNReal.tsum_mul_left,one_div,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
      rw [ENNReal.inv_mul_cancel (a:=2) (by norm_num) (by simp),mul_one]
end
end Katona
