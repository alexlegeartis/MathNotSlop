import ErdosHall.Growth

/-!
A prime just above a packed logarithm supplies a bounded divisor ratio.
The insertion identity E_insert_sum bounds the number of ways of accounting
for each successful outcome. All constants here are deliberately coarse.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical
namespace Scale

variable (d : Scale) {X L : ℝ} {s t : PS}

def Hit (t : PS) : Prop := ∃ x ∈ d.signed t, 0 < x ∧ x ≤ 4

lemma Hit.mono {d : Scale} (ht : Pr t) (h : s ⊆ t) (hh : d.Hit s) : d.Hit t := by
  obtain ⟨x,hx,he⟩ := hh
  exact ⟨x,d.signed_mono ht h hx,he⟩

def price (X : ℝ) (p : ℕ) (t : PS) : ℝ :=
  mark (0.0000001 * X < d.w p ∧ d.W t ≤ 2000000 * X ∧ d.Hit t)

lemma price_bound (hX : 0 < X) (ht : Pr t) :
    ∑ p ∈ t, d.price X p t ≤ 20000000000000 * mark (d.Hit t) := by
  by_cases hh : d.W t ≤ 2000000 * X ∧ d.Hit t
  · rw [mark_yes hh.2,mul_one]
    apply (mul_le_mul_iff_right₀ (show 0 < 0.0000001 * X by linarith)).mp
    rw [mul_sum]
    apply le_trans (b := d.W t)
    · apply sum_le_sum
      intro p hp
      have h := (d.w_bound (ht p hp).pos (dvd_refl _)).1
      unfold price mark
      split <;> linarith
    linarith [hh.1]
  simp only [price, hh, and_false,mark_no (by simp : ¬False),sum_const_zero]
  exact mul_nonneg (by norm_num) (mark_nonneg _)

def targets (X : ℝ) := d.band (0.0000001 * X) (1001 * X)

lemma priced {p : ℕ} (hX : 100000 ≤ X) (ht : Pr t) (hw : d.W t ≤ 1000000 * X)
    (hp : p ∈ d.targets X) (hn : p ∉ t) {x : ℝ} (hx : x ∈ d.signed t)
    (h : p ∈ d.band |x| (|x|+4)) : d.price X p (insert p t) = 1 := by
  obtain ⟨hpp,hlo,hhi⟩ := d.mem_band.mp hp
  obtain ⟨_,h₁,h₂⟩ := d.mem_band.mp h
  apply mark_yes
  refine ⟨hlo,?_,d.w p - |x|,?_,by linarith,by linarith⟩
  · unfold W
    rw [sum_insert hn]
    unfold W at hw
    linarith
  have hg : -|x| ∈ d.signed t := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact d.signed_neg ht hx
    rw [abs_of_nonpos h,neg_neg]
    exact hx
  rw [sub_eq_neg_add]
  exact d.signed_add ht hpp hn hg

lemma crowd {S : Finset ℝ} (hs : Spaced S) (p : ℕ) :
    (∑ x ∈ S, mark (p ∈ d.band |x| (|x|+4))) ≤ 10 := by
  have he (v : ℝ) : (∑ x ∈ S, mark (v ≤ x ∧ x ≤ v+4)) ≤ 5 := by
    rw [mark_sum S (fun x => v ≤ x ∧ x ≤ v+4)]
    have hh := spaced_bound (s := S.filter (fun x => v ≤ x ∧ x ≤ v+4))
      (fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (show v ≤ v+4 by linarith) (fun x hx => (mem_filter.mp hx).2)
    linarith
  trans (∑ x ∈ S, mark (d.w p-4 ≤ x ∧ x ≤ d.w p-4+4)) +
    (∑ x ∈ S, mark (-d.w p ≤ x ∧ x ≤ -d.w p+4))
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases hp : p ∈ d.band |x| (|x|+4)
    · obtain ⟨_,hl,hu⟩ := d.mem_band.mp hp
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h] at hl hu
        rw [mark_yes (show d.w p-4 ≤ x ∧ x ≤ d.w p-4+4 by constructor <;> linarith)]
        exact (mark_le _).trans (le_add_of_nonneg_right (mark_nonneg _))
      rw [abs_of_nonpos h] at hl hu
      rw [mark_yes (show -d.w p ≤ x ∧ x ≤ -d.w p+4 by constructor <;> linarith)]
      exact (mark_le _).trans (le_add_of_nonneg_left (mark_nonneg _))
    rw [mark_no hp]
    exact add_nonneg (mark_nonneg _) (mark_nonneg _)
  linarith [he (d.w p-4),he (-d.w p)]

lemma large_mass (hX : 100000000 ≤ X) (hs : Pr s) (hw : d.W s ≤ 1000 * X)
    (hd : d.dense X s) :
    0.0000000001 ≤ ∑ p ∈ d.targets X, 1 / (p:ℝ) *
      ∑ x ∈ d.pack s, mark (p ∈ d.band |x| (|x|+4)) := by
  have hi : 0 < X := by linarith
  let S := d.pack s
  let g (x : ℝ) := mark (|x| ≤ 0.0000001 * X)
  have hg : ∑ x ∈ S, g x ≤ 0.0000002 * X + 1 := by
    unfold g
    rw [mark_sum S (fun x => |x| ≤ 0.0000001 * X)]
    have h := spaced_bound (s := S.filter (fun x => |x| ≤ 0.0000001 * X))
      (fun x hx y hy => (d.pack_info s).2.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (show -(0.0000001 * X) ≤ 0.0000001 * X by linarith)
      (fun x hx => abs_le.mp (mem_filter.mp hx).2)
    linarith
  let v (x : ℝ) := ∑ p ∈ d.targets X, 1 / (p:ℝ) * mark (p ∈ d.band |x| (|x|+4))
  have hv (x : ℝ) (hx : x ∈ S) : 2 * (1 - g x) ≤ (1001 * X) * v x := by
    have hv0 : 0 ≤ v x := sum_nonneg (fun _ _ => mul_nonneg (by positivity) (mark_nonneg _))
    by_cases hl : |x| ≤ 0.0000001 * X
    · unfold g
      rw [mark_yes hl,sub_self,mul_zero]
      exact mul_nonneg (by linarith) hv0
    have hu := (d.signed_bound hs ((d.pack_info s).1 hx)).trans hw
    have hsub : d.band |x| (|x|+4) ⊆ d.targets X := by
      intro p hp
      obtain ⟨hp,hlo,hhi⟩ := d.mem_band.mp hp
      exact d.mem_band.mpr ⟨hp,by linarith,by linarith⟩
    have he : v x = mass (d.band |x| (|x|+4)) := by
      unfold v mass
      symm
      apply Eq.trans _ (sum_subset hsub (f := fun p : ℕ => 1 / (p:ℝ) * mark (p ∈ d.band |x| (|x|+4)))
        (fun p _ hn => by simp [mark_no hn]))
      exact sum_congr rfl fun p hp => by simp [mark_yes hp]
    apply le_trans (b := (|x|+4) * v x)
    · unfold g
      rw [mark_no hl,he]
      linarith [d.mass_ge (abs_nonneg x) (show |x| ≤ |x|+4 by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) hv0
  have he := sum_le_sum hv
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at he
  change 0.000001 * X < (S.card : ℝ) at hd
  simp only [mul_sum]
  rw [sum_comm]
  change _ ≤ ∑ x ∈ S, v x
  apply (mul_le_mul_iff_right₀ (show 0 < 1001 * X by linarith)).mp
  linarith

lemma old_mass (hX : 10^40 ≤ X) (ht : Pr t) (hw : d.W t ≤ 1000000 * X) :
    (∑ p ∈ d.targets X, 1 / (p:ℝ) * mark (p ∈ t)) ≤ 0.000000000001 := by
  have hi : 0 < X := by linarith
  let a := 0.0000001 * X
  have ha : 0 < a := by unfold a; linarith
  apply (mul_le_mul_iff_right₀ (mul_pos ha ha)).mp
  rw [mul_sum]
  apply le_trans (b := d.W t)
  · trans ∑ p ∈ (d.targets X).filter (· ∈ t), d.w p
    · rw [sum_filter]
      apply sum_le_sum
      intro p hp
      by_cases h : p ∈ t
      · rw [mark_yes h,mul_one,if_pos h,mul_one_div]
        have h₁ : a ≤ d.w p := (d.mem_band.mp hp).2.1.le
        have h₂ : d.w p ≤ p := by
          have hpos : (0:ℝ) < p := by exact_mod_cast (ht p h).pos
          apply (div_le_iff₀ d.pos).mpr
          nlinarith [log_le_sub_one_of_pos hpos,d.big]
        exact (div_le_iff₀ (ha.trans_le (h₁.trans h₂))).mpr
          (mul_le_mul h₁ (h₁.trans h₂) ha.le (ha.le.trans h₁))
      rw [mark_no h,if_neg h,mul_zero,mul_zero]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      (fun p hp _ => (d.w_bound (ht p hp).pos (dvd_refl _)).1)
  unfold a
  nlinarith [mul_le_mul_of_nonneg_right hX hi.le]

lemma buy (hX : 10^40 ≤ X) (ht : Pr t) (h : s ⊆ t)
    (hw : d.W t ≤ 1000000 * X) (hs : d.W s ≤ 1000 * X) (hd : d.dense X s) :
    0.000000000001 ≤ ∑ p ∈ d.targets X, 1 / (p:ℝ) * d.price X p (insert p t) := by
  have hL := d.large_mass (by linarith : 100000000 ≤ X) (ht.sub h) hs hd
  have he : (∑ p ∈ d.targets X, 1 / (p:ℝ) * ∑ x ∈ d.pack s, mark (p ∈ d.band |x| (|x|+4))) ≤
      ∑ p ∈ d.targets X, (10 * (1 / (p:ℝ) * mark (p ∈ t)) +
        10 * (1 / (p:ℝ) * d.price X p (insert p t))) := by
    apply sum_le_sum
    intro p hp
    rw [← mul_add, ← mul_add, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hn : p ∈ t
    · rw [mark_yes hn]
      exact (d.crowd (d.pack_info s).2.1 p).trans (le_mul_of_one_le_right (by norm_num)
        (le_add_of_nonneg_right (mark_nonneg _)))
    rw [mark_no hn,zero_add]
    by_cases hy : ∃ x ∈ d.pack s, p ∈ d.band |x| (|x|+4)
    · obtain ⟨x,hx,hp'⟩ := hy
      rw [d.priced (by linarith : 100000 ≤ X) ht hw hp hn
        (d.signed_mono ht h ((d.pack_info s).1 hx)) hp',mul_one]
      exact d.crowd (d.pack_info s).2.1 p
    rw [sum_eq_zero (fun x hx => mark_no (show p ∉ d.band |x| (|x|+4) from
      fun hh => hy ⟨x,hx,hh⟩))]
    exact mul_nonneg (by norm_num) (mark_nonneg _)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  linarith [d.old_mass hX ht hw]

lemma hit_block (k : ℝ) :
    ∃ U : PS, Pr U ∧ (∀ p ∈ U, k < d.w p) ∧ 1e-30 ≤ E U (fun t => mark (d.Hit t)) := by
  let K := max k 1
  let L := 10^40 * K
  have hK : 1 ≤ K := le_max_right ..
  have hL : (10:ℝ)^40 ≤ L := by unfold L; linarith
  obtain ⟨X,hX,hD⟩ := d.dense_scale (by linarith : 100000 ≤ L)
  let B := d.band L X
  let U := d.band K (1001*X)
  have hu : Pr U := d.pr_band _ _
  have hx : 0 < X := by linarith
  have h₁ : K ≤ L := by unfold L; linarith
  have h₂ : K ≤ 0.0000001 * X := by unfold L at hX; linarith
  have hb : B ⊆ U := by
    intro p hp
    obtain ⟨hp,hl,hh⟩ := d.mem_band.mp hp
    exact d.mem_band.mpr ⟨hp,by linarith,by linarith⟩
  have ht : d.targets X ⊆ U := by
    intro p hp
    obtain ⟨hp,hl,hh⟩ := d.mem_band.mp hp
    exact d.mem_band.mpr ⟨hp,by linarith,hh⟩
  refine ⟨U,hu,fun p hp => lt_of_le_of_lt (le_max_left k 1) (d.mem_band.mp hp).2.1,?_⟩
  have he : E U (fun t => mark (d.dense X (t ∩ B))) ≤ E U (fun t =>
      (1 / (1000*X)) * d.W (t ∩ B) + (1 / (1000000*X)) * d.W t +
      1e12 * (∑ p ∈ U, 1 / (p:ℝ) * d.price X p (insert p t))) := by
    apply E_mono
    intro t h
    have hp := hu.sub h
    have hs := hp.sub (inter_subset_left (s₂ := B))
    have hws := d.W_nonneg hs
    have hwt := d.W_nonneg hp
    have hnn (p : ℕ) : 0 ≤ 1 / (p:ℝ) * d.price X p (insert p t) :=
      mul_nonneg (by positivity) (mark_nonneg _)
    have hp0 : 0 ≤ ∑ p ∈ U, 1 / (p:ℝ) * d.price X p (insert p t) := sum_nonneg (fun p _ => hnn p)
    have ha := mul_nonneg (by positivity : 0 ≤ 1 / (1000*X)) hws
    have hb' := mul_nonneg (by positivity : 0 ≤ 1 / (1000000*X)) hwt
    by_cases hw : d.W t ≤ 1000000 * X
    · by_cases hw' : d.W (t ∩ B) ≤ 1000 * X
      · by_cases hd : d.dense X (t ∩ B)
        · have he := (d.buy (hL.trans hX) hp inter_subset_left hw hw' hd).trans
            (sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => hnn p))
          rw [mark_yes hd]
          linarith only [ha,hb',he]
        rw [mark_no hd]
        linarith only [ha,hb',hp0]
      have he : 1 ≤ 1 / (1000*X) * d.W (t ∩ B) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      linarith only [he,hb',hp0,mark_le (d.dense X (t ∩ B))]
    have he : 1 ≤ 1 / (1000000*X) * d.W t := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    linarith only [he,ha,hp0,mark_le (d.dense X (t ∩ B))]
  rw [E_extend hb (fun t => mark (d.dense X t)),E_add,E_add,E_mul,E_mul,E_mul,
    E_extend hb d.W,E_insert_sum] at he
  have hh : E U (fun t => ∑ p ∈ t, d.price X p t) ≤
      E U (fun t => 20000000000000 * mark (d.Hit t)) :=
    E_mono fun t ht => d.price_bound hx (hu.sub ht)
  rw [E_mul] at hh
  have ha : 1 / (1000*X) * E B d.W ≤ 0.002 := by
    rw [one_div, inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have h := d.W_avg (by linarith : 0 ≤ L) hX
    unfold B
    linarith
  have hc : 1 / (1000000*X) * E U d.W ≤ 0.002 := by
    rw [one_div, inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have h := d.W_avg (by linarith : 0 ≤ K) (show K ≤ 1001 * X by linarith)
    unfold U
    linarith
  change 0.01 < E B _ at hD
  linarith only [ha,hc,hD,he,hh]

end Scale
end ErdosHall
