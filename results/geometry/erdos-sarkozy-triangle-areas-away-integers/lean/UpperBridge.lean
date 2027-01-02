import Core
import Upper
namespace TriangleArea
open Set Filter Topology
noncomputable section
lemma nearest_iff (e x : ℝ) :
    Away e x ↔ e<min (x-(⌊x⌋:ℝ)) ((⌊x⌋:ℝ)+1-x) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  constructor
  · intro h
    apply lt_min
    · have H := h ⌊x⌋
      rwa [abs_of_nonneg (by linarith)] at H
    · have H := h (⌊x⌋+1)
      push_cast at H
      rw [abs_of_neg (by linarith)] at H
      linarith
  · intro h n
    by_cases hn : n≤⌊x⌋
    · have H : (n:ℝ)≤(⌊x⌋:ℝ) := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]
      exact (lt_min_iff.mp h).1.trans_le (by linarith)
    · have hn' : ⌊x⌋+1≤n := by omega
      have H : (⌊x⌋:ℝ)+1≤(n:ℝ) := by exact_mod_cast hn'
      rw [abs_of_nonpos (by linarith)]
      exact (lt_min_iff.mp h).2.trans_le (by linarith)
lemma away_lt_half {e x : ℝ} (h : Away e x) : e<1/2 := by
  rw [nearest_iff] at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  linarith
/-- The sole non-mathlib analytic theorem used for the upper estimate: CPZ
    Thm 1.8 on actual configurations in the unit square. -/
def HeilbronnInput : Prop := ∀ η:ℝ,0<η → ∃ C:ℝ,0<C ∧
  ∀ n : ℕ, 3≤n → ∀ P : Fin n→Pt, Function.Injective P →
    (∀ i, (P i).1∈Icc (0:ℝ) 1 ∧ (P i).2∈Icc (0:ℝ) 1) →
    ∃ i j k, i≠j ∧ j≠k ∧ k≠i ∧ area (P i) (P j) (P k)≤C*(n:ℝ)^(-7/6+η)
def scale (N : ℝ) (x : Pt) : Pt := ((x.1+N)/(2*N),(x.2+N)/(2*N))
lemma scale_square {N : ℝ} (hN:0<N) {x : Pt} (hx:radius x≤N) :
    (scale N x).1∈Icc (0:ℝ) 1 ∧ (scale N x).2∈Icc (0:ℝ) 1 := by
  obtain ⟨hh,hj⟩ := coordinate_le hx
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  obtain ⟨hc,hd⟩ := abs_le.mp hj
  change (0≤(x.1+N)/(2*N) ∧ (x.1+N)/(2*N)≤1) ∧
    (0≤(x.2+N)/(2*N) ∧ (x.2+N)/(2*N)≤1)
  exact ⟨⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩,
    ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩
lemma scale_inj {N:ℝ} (hN:0<N) : Function.Injective (scale N) := by
  intro x y he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change (x.1+N)/(2*N)=(y.1+N)/(2*N) at h1
  change (x.2+N)/(2*N)=(y.2+N)/(2*N) at h2
  field_simp [hN.ne'] at h1 h2
  exact Prod.ext (by linarith) (by linarith)
lemma area_scale {N:ℝ} (hN:0<N) (x y z : Pt) :
    area (scale N x) (scale N y) (scale N z)=area x y z/(4*N^2) := by
  unfold area
  have H : signed (scale N x) (scale N y) (scale N z)=signed x y z/(4*N^2) := by
    unfold signed det scale
    dsimp only
    field_simp [hN.ne']
    <;> ring
  rw [H,abs_div,abs_of_pos (by positivity : 0<4*N^2)]
lemma witness_mono {e N M : ℝ} (h : N≤M) {n : ℕ} (hw : Witness e N n) : Witness e M n := by
  obtain ⟨P,hP,hR,hG⟩ := hw
  exact ⟨P,hP,fun i=>(hR i).trans h,hG⟩
lemma witness_zero (e N : ℝ) : Witness e N 0 := by
  refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
lemma config_upper (H:HeilbronnInput) {e : ℝ} (he:0<e) {δ:ℝ} (hd:0<δ) :
    ∃ K:ℝ, 0<K ∧ ∀ N≥1,∀ n:ℕ,Witness e N n → (n:ℝ)≤K*N^(12/7+δ) := by
  obtain ⟨η,hη,hη',hηeq⟩ := AreaScale.upper_exponent hd
  obtain ⟨C,hC,h⟩ := H η hη
  let K0 : ℝ := (4*C/e)^(1/(7/6-η):ℝ)
  let K := max 3 K0
  have hK0 : 0<K0 := by dsimp [K0]; positivity
  have hK : 0<K := (by norm_num : (0:ℝ)<3).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro N hN n hw
  have hN0 : 0<N := by linarith
  by_cases hn:3≤n
  · obtain ⟨P,hP,hR,hG⟩ := hw
    let Q := scale N ∘ P
    have hc : ∀ i,(Q i).1∈Icc (0:ℝ) 1 ∧ (Q i).2∈Icc (0:ℝ) 1 := fun i=>scale_square hN0 (hR i)
    obtain ⟨i,j,k,hij,hjk,hki,hh⟩ := h n hn Q ((scale_inj hN0).comp hP) hc
    have Harea := hG i j k hij hjk hki 0
    simp [Int.cast_zero,sub_zero,area,abs_abs] at Harea
    have Harea' : e<area (P i) (P j) (P k) := Harea
    change area (scale N (P i)) (scale N (P j)) (scale N (P k))≤_ at hh
    rw [area_scale hN0] at hh
    have hb : e/(4*N^2)≤C*(n:ℝ)^(-(7/6-η)) := by
      rw [show -(7/6-η)= -7/6+η by ring]
      exact (div_le_div_of_nonneg_right Harea'.le (by positivity)).trans hh
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hh' := AreaScale.upper_transfer hN0 hn0 he hC (sub_pos.mpr hη') (by rw [mul_comm,hηeq] : (7/6-η)*(12/7+δ)=2) hb
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hn' : (n:ℝ)≤3 := by exact_mod_cast (show n≤3 by omega)
    have hf : 1≤N^(12/7+δ) := Real.one_le_rpow hN (by positivity)
    exact (hn'.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hK.le hf)
lemma config_bdd (H:HeilbronnInput) {e N:ℝ} (he:0<e) (hN:1≤N) :
    BddAbove {n | Witness e N n} := by
  obtain ⟨K,hK,h⟩ := config_upper H he (show 0<(1:ℝ) by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (K*N^(12/7+1:ℝ))
  refine ⟨m,?_⟩
  intro n hn
  exact_mod_cast (h N hN n hn).trans hm.le
lemma extremal_mem (H:HeilbronnInput) {e N:ℝ} (he:0<e) (hN:1≤N) :
    Witness e N (extremal e N) :=
  Nat.sSup_mem ⟨0,witness_zero _ _⟩ (config_bdd H he hN)
lemma witness_le_extremal (H:HeilbronnInput) {e N:ℝ} (he:0<e) (hN:1≤N) {n:ℕ}
    (hw : Witness e N n) : n≤extremal e N := le_csSup (config_bdd H he hN) hw
theorem extremal_upper (H:HeilbronnInput) {e : ℝ} (he:0<e) {δ:ℝ} (hd:0<δ) :
    ∃ K:ℝ, 0<K ∧ ∀ N≥1, (extremal e N:ℝ)≤K*N^(12/7+δ) := by
  obtain ⟨K,hK,h⟩ := config_upper H he hd
  exact ⟨K,hK,fun N hN=>h N hN _ (extremal_mem H he hN)⟩
end
end TriangleArea
