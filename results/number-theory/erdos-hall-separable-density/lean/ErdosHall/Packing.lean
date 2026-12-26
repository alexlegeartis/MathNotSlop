import ErdosHall.Primes

/-!
A maximal-cardinality separated subset of the logarithms of divisor ratios.
After adjoining a prime we keep three translates of the points that do not
collide with another translate. The logarithmic gain is additive.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical
def radix (s : PS) := ∏ p ∈ s, p

lemma pr_pos {s : PS} (h : Pr s) : 0 < radix s :=
  prod_pos fun p hp => (h p hp).pos

lemma radix_mono {s u : PS} (h : s ⊆ u) : radix s ∣ radix u :=
  Finset.prod_dvd_prod_of_subset s u id h

def Spaced (s : Finset ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |x-y|

lemma spaced_bound {s : Finset ℝ} (hs : Spaced s) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) : (s.card:ℝ) ≤ b - a + 1 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp; linarith
    let m := s.min' ne
    have hm := s.min'_mem ne
    by_cases ht : m+1 ≤ b
    · have he := ih (s.erase m) (erase_ssubset hm)
        (fun x hx y hy => hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) ht (by
          intro x hx
          obtain ⟨hne,hx⟩ := mem_erase.mp hx
          have hp := hs x hx m hm hne
          rw [abs_of_nonneg (sub_nonneg.mpr (s.min'_le x hx))] at hp
          exact ⟨by linarith, (h x hx).2⟩)
      rw [← card_erase_add_one hm, Nat.cast_add, Nat.cast_one]
      linarith [(h m hm).1]
    · have he : s = {m} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨hm,fun x hx => ?_⟩
        by_contra hn
        have hp := hs x hx m hm hn
        rw [abs_of_nonneg (sub_nonneg.mpr (s.min'_le x hx))] at hp
        linarith [(h x hx).2]
      rw [he,card_singleton,Nat.cast_one]
      linarith

namespace Scale
variable (d : Scale)

def signed (s : PS) : Finset ℝ :=
  (((radix s).divisors) ×ˢ (radix s).divisors).image fun r => d.w r.1 - d.w r.2

lemma mem_signed {s : PS} (hs : Pr s) {x : ℝ} :
    x ∈ d.signed s ↔ ∃ a b : ℕ, a ∣ radix s ∧ b ∣ radix s ∧ d.w a - d.w b = x := by
  simp [signed, Nat.mem_divisors, (pr_pos hs).ne', Prod.exists, and_assoc]

lemma w_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : d.w (a*b) = d.w a + d.w b := by
  simp [w, log_mul (by positivity : (a:ℝ) ≠ 0) (by positivity : (b:ℝ) ≠ 0), add_div]

lemma w_radix {s : PS} (hs : Pr s) : d.w (radix s) = d.W s := by
  unfold w radix W
  rw [Nat.cast_prod, log_prod (by intro p hp; exact_mod_cast (hs p hp).ne_zero), sum_div]
  rfl

lemma w_bound {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : 0 ≤ d.w a ∧ d.w a ≤ d.w b := by
  have ha := Nat.pos_of_dvd_of_pos h hb
  exact ⟨div_nonneg (log_nonneg (by exact_mod_cast ha)) d.pos.le,
    div_le_div_of_nonneg_right (log_le_log (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hb h)) d.pos.le⟩

lemma W_nonneg {s : PS} (hs : Pr s) : 0 ≤ d.W s := by
  rw [← d.w_radix hs]
  exact (d.w_bound (pr_pos hs) (dvd_refl _)).1

lemma signed_bound {s : PS} (hs : Pr s) {x : ℝ} (hx : x ∈ d.signed s) : |x| ≤ d.W s := by
  obtain ⟨a,b,ha,hb,rfl⟩ := (d.mem_signed hs).mp hx
  rw [← d.w_radix hs, abs_le]
  constructor <;> linarith [d.w_bound (pr_pos hs) ha,d.w_bound (pr_pos hs) hb]

lemma signed_mono {s u : PS} (hu : Pr u) (h : s ⊆ u) : d.signed s ⊆ d.signed u := by
  intro x hx
  obtain ⟨a,b,ha,hb,rfl⟩ := (d.mem_signed (hu.sub h)).mp hx
  exact (d.mem_signed hu).mpr ⟨a,b,ha.trans (radix_mono h),hb.trans (radix_mono h),rfl⟩

lemma signed_neg {s : PS} (hs : Pr s) {x : ℝ} (hx : x ∈ d.signed s) : -x ∈ d.signed s := by
  obtain ⟨a,b,ha,hb,rfl⟩ := (d.mem_signed hs).mp hx
  exact (d.mem_signed hs).mpr ⟨b,a,hb,ha,by ring⟩

lemma signed_add {s : PS} (hs : Pr s) {p : ℕ} (hp : p.Prime) (hh : p ∉ s)
    {x : ℝ} (hx : x ∈ d.signed s) : x + d.w p ∈ d.signed (insert p s) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := (d.mem_signed hs).mp hx
  have hu : Pr (insert p s) := by
    intro q hq; rcases mem_insert.mp hq with rfl|hq
    · exact hp
    exact hs q hq
  apply (d.mem_signed hu).mpr
  rw [show radix (insert p s) = p * radix s by unfold radix; rw [prod_insert hh]]
  exact ⟨p*a,b,mul_dvd_mul_left p ha,dvd_mul_of_dvd_right hb _,
    by rw [d.w_mul hp.pos (Nat.pos_of_dvd_of_pos ha (pr_pos hs))]; ring⟩

def packs (s : PS) := (d.signed s).powerset.filter Spaced

lemma has_pack (s : PS) : (d.packs s).Nonempty :=
  ⟨∅,by simp [packs, Spaced]⟩

def pack (s : PS) := (exists_max_image (d.packs s) Finset.card (d.has_pack s)).choose

lemma pack_info (s : PS) :
    d.pack s ⊆ d.signed s ∧ Spaced (d.pack s) ∧
      ∀ t ⊆ d.signed s, Spaced t → t.card ≤ (d.pack s).card := by
  have h := (exists_max_image (d.packs s) Finset.card (d.has_pack s)).choose_spec
  unfold pack
  simpa [packs, and_assoc] using h

def size (s : PS) : ℝ := (d.pack s).card
def score (s : PS) := log (d.size s)

lemma size_one {s : PS} (hs : Pr s) : 1 ≤ d.size s := by
  have h := (d.pack_info s).2.2 {0} (by
    rw [singleton_subset_iff]
    exact (d.mem_signed hs).mpr ⟨1,1,one_dvd _,one_dvd _,by ring⟩) (by simp [Spaced])
  simpa [size] using h

lemma size_le {s : PS} (hs : Pr s) : d.size s ≤ 2 * d.W s + 1 := by
  have he := spaced_bound (d.pack_info s).2.1
    (show -d.W s ≤ d.W s by linarith [d.W_nonneg hs])
    (fun x hx => abs_le.mp (d.signed_bound hs ((d.pack_info s).1 hx)))
  unfold size
  linarith

lemma size_mono {s u : PS} (hu : Pr u) (h : s ⊆ u) : d.size s ≤ d.size u :=
  Nat.cast_le.mpr ((d.pack_info u).2.2 _ ((d.pack_info s).1.trans (d.signed_mono hu h))
    (d.pack_info s).2.1)

lemma score_mono {s u : PS} (hu : Pr u) (h : s ⊆ u) : d.score s ≤ d.score u :=
  log_le_log (by linarith [d.size_one (hu.sub h)]) (d.size_mono hu h)

lemma score_nonneg {s : PS} (hs : Pr s) : 0 ≤ d.score s := log_nonneg (d.size_one hs)

def bad (s : Finset ℝ) (r : ℝ) (x : ℝ) : Prop :=
  ∃ y ∈ s, |(|x-y|) - r| < 1 ∨ |(|x-y|) - 2*r| < 1

def loss (s : PS) (p : ℕ) : ℝ := ((d.pack s).filter (bad (d.pack s) (d.w p))).card

lemma mem_clear {s : Finset ℝ} {x y r : ℝ} (hx : ¬bad s r x) (hy : y ∈ s) (hr : 1 ≤ r) :
    1 ≤ |x-y-r| ∧ 1 ≤ |x-y+r| ∧ 1 ≤ |x-y-2*r| ∧ 1 ≤ |x-y+2*r| := by
  unfold bad at hx
  push Not at hx
  have hh := hx y hy
  rcases le_total 0 (x-y) with h|h
  · rw [abs_of_nonneg h] at hh
    -- We use positive shifts only.
    grind [abs_eq_max_neg]
  · rw [abs_of_nonpos h] at hh
    grind [abs_eq_max_neg]

lemma triple {s : PS} (hs : Pr s) {p : ℕ} (hp : p.Prime) (hh : p ∉ s)
    (hw : 1 ≤ d.w p) : 3 * (d.size s - d.loss s p) ≤ d.size (insert p s) := by
  let g := (d.pack s).filter (fun x => ¬ bad (d.pack s) (d.w p) x)
  let I : Finset ℝ := {-1,0,1}
  let f (z : ℝ × ℝ) := z.1 + z.2 * d.w p
  have hu : Pr (insert p s) := by
    intro q hq; rcases mem_insert.mp hq with rfl|hq
    · exact hp
    exact hs q hq
  have sub : (g ×ˢ I).image f ⊆ d.signed (insert p s) := by
    intro y hy
    obtain ⟨⟨x,i⟩,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hi⟩ := mem_product.mp hi
    have ha := (d.pack_info s).1 (mem_filter.mp hx).1
    simp only [I,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simpa [f,sub_eq_add_neg,add_comm] using d.signed_neg hu (d.signed_add hs hp hh (d.signed_neg hs ha))
    · simpa [f] using d.signed_mono hu (subset_insert p s) ha
    · simpa [f] using d.signed_add hs hp hh ha
  have he : ∀ z ∈ g ×ˢ I, ∀ z' ∈ g ×ˢ I, z ≠ z' → 1 ≤ |f z - f z'| := by
    rintro ⟨x,i⟩ hi ⟨y,j⟩ hj hne
    obtain ⟨hx,hi⟩ := mem_product.mp hi
    obtain ⟨hy,hj⟩ := mem_product.mp hj
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    have hy := (mem_filter.mp hy).1
    have hsep := (d.pack_info s).2.1 x hx y hy
    have hc := mem_clear hb hy hw
    simp only [I,mem_insert,mem_singleton] at hi hj
    simp only [f]
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
    · rw [add_sub_add_right_eq_sub]; exact hsep (by grind)
    · convert hc.1 using 2; ring
    · convert hc.2.2.1 using 2; ring
    · convert hc.2.1 using 2; ring
    · rw [add_sub_add_right_eq_sub]; exact hsep (by grind)
    · convert hc.1 using 2; ring
    · convert hc.2.2.2 using 2; ring
    · convert hc.2.1 using 2; ring
    · rw [add_sub_add_right_eq_sub]; exact hsep (by grind)
  have inj : Set.InjOn f (↑(g ×ˢ I)) := by
    intro a ha b hb hab
    by_contra hne
    have ht := he a ha b hb hne
    norm_num [hab] at ht
  have ht := (d.pack_info (insert p s)).2.2 _ sub (by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact he x hx y hy (fun h => hab (h ▸ rfl)))
  rw [card_image_of_injOn inj,card_product,show I.card = 3 by norm_num [I]] at ht
  have hc : ((d.pack s).filter (bad (d.pack s) (d.w p))).card + g.card = (d.pack s).card :=
    card_filter_add_card_filter_not ..
  have ht' : (g.card:ℝ) * 3 ≤ (d.pack (insert p s)).card := by exact_mod_cast ht
  have hc' := congrArg (Nat.cast (R:=ℝ)) hc
  rw [Nat.cast_add] at hc'
  unfold size loss
  linarith only [ht',hc']

lemma grow {s : PS} (hs : Pr s) {p : ℕ} (hp : p.Prime) (hh : p ∉ s)
    (hw : 1 ≤ d.w p) :
    1.08 - 3 * d.loss s p / d.size s ≤ d.score (insert p s) - d.score s := by
  have hu : Pr (insert p s) := by
    intro q hq; rcases mem_insert.mp hq with rfl|hq
    · exact hp
    exact hs q hq
  have hm := d.size_mono hu (subset_insert p s)
  have h0 : 0 < d.size s := by linarith [d.size_one hs]
  have h1 := h0.trans_le hm
  have h3 : 1.08 ≤ log 3 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < exp 1 / 3)
    rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h
    linarith [exp_one_lt_d9]
  have h := log_le_sub_one_of_pos (show 0 < 3 * d.size s / d.size (insert p s) from div_pos (mul_pos (by norm_num) h0) h1)
  rw [log_div (mul_pos (by norm_num) h0).ne' h1.ne',log_mul (by norm_num) h0.ne'] at h
  have hl : 0 ≤ d.loss s p := Nat.cast_nonneg _
  have he : 3 * d.size s / d.size (insert p s) ≤ 1 + 3 * d.loss s p / d.size s := by
    rw [div_le_iff₀ h1, add_mul, one_mul]
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 * d.loss s p / d.size s from div_nonneg (mul_nonneg (by norm_num) hl) h0.le)
    rw [div_mul_cancel₀ _ h0.ne'] at ht
    linarith [d.triple hs hp hh hw]
  unfold score
  linarith

end Scale
end ErdosHall
