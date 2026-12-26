import ErdosHall.Clusters

/-!
Strict separation, reflected cuts and the square obstruction. Every triple
controls the ratio of the two integers, irrespective of their divisor counts.
-/

open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical
def Separates (n m : ℕ) : Prop :=
  ∀ a b : ℕ, a ∣ n → b ∣ n → 1 < a → a < b → ∃ c : ℕ, c ∣ m ∧ a < c ∧ c < b

def Interlock (n m : ℕ) : Prop := Separates n m ∧ Separates m n

def Separable (n : ℕ) : Prop := 0 < n ∧ ∃ m : ℕ, 0 < m ∧ Interlock n m

def A (N : ℕ) := ((Icc 1 N).filter Separable).card

variable {n m : ℕ}
lemma Interlock.symm (h : Interlock n m) : Interlock m n := ⟨h.2,h.1⟩

lemma gap_card {s t : PS}
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → ∃ c ∈ t, a < c ∧ c < b) : s.card ≤ t.card + 1 := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp
    let a := s.min' ne
    have ha : a ∈ s := min'_mem s ne
    have he := card_erase_add_one ha
    rcases (s.erase a).eq_empty_or_nonempty with he'|ne'
    · rw [he',card_empty] at he
      omega
    let b := (s.erase a).min' ne'
    have hb : b ∈ s.erase a := min'_mem _ ne'
    obtain ⟨hn,hb'⟩ := mem_erase.mp hb
    obtain ⟨c,hc,hac,hcb⟩ := h a ha b hb' (lt_of_le_of_ne (s.min'_le b hb') hn.symm)
    have hh := ih (s.erase a) (erase_ssubset ha) (show ∀ x ∈ s.erase a, ∀ y ∈ s.erase a, x < y → ∃ d ∈ t.erase c, x < d ∧ d < y from by
      intro x hx y hy hxy
      obtain ⟨d,hd,hxd,hdy⟩ := h x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
      have hx' : b ≤ x := min'_le _ _ hx
      exact ⟨d,mem_erase.mpr ⟨by omega,hd⟩,hxd,hdy⟩)
    have he' := card_erase_add_one hc
    omega

lemma restricted {P : ℕ → Prop} [DecidablePred P] (h : Separates n m) (hn : 0 < n)
    (hm : 0 < m) (hp : ∀ a b c, P a → P b → a < c → c < b → P c) :
    (n.divisors.filter P).card ≤ (m.divisors.filter P).card + 1 := by
  let S := n.divisors.filter P
  let T := m.divisors.filter P
  have hg : (S.erase 1).card ≤ (T.erase 1).card + 1 := by
    apply gap_card
    intro a ha b hb hab
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    obtain ⟨ha,hpa⟩ := mem_filter.mp ha
    obtain ⟨hb,hpb⟩ := mem_filter.mp (mem_of_mem_erase hb)
    have ha' := Nat.pos_of_mem_divisors ha
    obtain ⟨c,hc,hac,hcb⟩ := h a b (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1
      (by omega) hab
    exact ⟨c,mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc,hm.ne'⟩,
      hp a b c hpa hpb hac hcb⟩⟩,hac,hcb⟩
  change S.card ≤ T.card + 1
  by_cases hh : P 1
  · have hs : 1 ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,hh⟩
    have ht : 1 ∈ T := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩,hh⟩
    have h₁ := card_erase_add_one hs
    have h₂ := card_erase_add_one ht
    omega
  rwa [erase_eq_of_notMem (show 1 ∉ S from fun h => hh (mem_filter.mp h).2),
    erase_eq_of_notMem (show 1 ∉ T from fun h => hh (mem_filter.mp h).2)] at hg

lemma count_gap (h : Separates n m) (hn : 0 < n) (hm : 0 < m) :
    n.divisors.card ≤ m.divisors.card + 1 := by
  simpa using restricted (P := fun _ => True) h hn hm (by simp)

lemma reflect {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (n : ℕ)
    (he : ∀ a ∈ n.divisors, P a ↔ Q (n/a)) :
    (n.divisors.filter P).card = (n.divisors.filter Q).card := by
  have hm (a : ℕ) (ha : a ∈ n.divisors) : n/a ∈ n.divisors := by
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp ha
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hn⟩
  have hi (a : ℕ) (ha : a ∈ n.divisors) : n/(n/a) = a :=
    Nat.div_div_self (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp ha).2
  apply card_bij' (fun a _ => n/a) (fun b _ => n/b)
  · intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm a ha,(he a ha).mp hp⟩
  · intro b hb
    obtain ⟨hb,hq⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm b hb,(he _ (hm b hb)).mpr (by rwa [hi b hb])⟩
  · exact fun a ha => hi a (mem_filter.mp ha).1
  · exact fun b hb => hi b (mem_filter.mp hb).1

lemma even_count (hn : ¬∃ a : ℕ, n = a*a) : Even n.divisors.card := by
  have he := reflect (P := fun a => a < n/a) (Q := fun a => ¬ a < n/a) n (by
    intro a ha
    obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp ha
    have hne : n/a ≠ a := fun hh => hn ⟨a, (Nat.div_mul_cancel hd).symm.trans (by rw [hh])⟩
    dsimp
    rw [Nat.div_div_self hd h0]
    omega)
  have h := card_filter_add_card_filter_not (s := n.divisors) (fun a => a < n/a)
  rw [← h,← he]
  exact Even.add_self _

namespace Scale
variable (d : Scale)

def low (n : ℕ) (x : ℝ) := n.divisors.filter fun a => d.w a ≤ x
def high (n : ℕ) (x : ℝ) := n.divisors.filter fun a => x ≤ d.w a

lemma reflect_low (n : ℕ) (x : ℝ) :
    (d.low n x).card = (d.high n (d.w n - x)).card := by
  apply reflect
  intro a ha
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp ha
  have hh := d.w_mul (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (Nat.pos_of_ne_zero h0))
    (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0))
  rw [Nat.div_mul_cancel hd] at hh
  constructor <;> intro <;> linarith

lemma low_gap (hn : 0 < n) (hm : 0 < m) (h : Separates n m) (x : ℝ) :
    (d.low n x).card ≤ (d.low m x).card + 1 := by
  apply restricted h hn hm
  intro a b c ha hb hac hcb
  exact le_trans (d.w_lt (by omega : 0 < c) (by omega : 0 < b) |>.mpr hcb).le hb

lemma high_gap (hn : 0 < n) (hm : 0 < m) (h : Separates n m) (x : ℝ) :
    (d.high n x).card ≤ (d.high m x).card + 1 := by
  -- A lower endpoint of zero is irrelevant for the divisors.
  have he (r : ℕ) : d.high r x = r.divisors.filter (fun a => 0 < a ∧ x ≤ d.w a) := by
    ext a
    simp only [high,mem_filter]
    exact ⟨fun h => ⟨h.1,Nat.pos_of_mem_divisors h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he,he]
  apply restricted h hn hm
  intro a b c ha hb hac hcb
  have hc := ha.1.trans hac
  exact ⟨hc,ha.2.trans ((d.w_lt ha.1 hc).mpr hac).le⟩

lemma shift_gap (hn : 0 < n) (hm : 0 < m) (h : Interlock n m) (x : ℝ) :
    (d.low n x).card ≤ (d.low n (x - |d.w m - d.w n|)).card + 2 := by
  rcases le_total (d.w n) (d.w m) with he|he
  · have hh := d.low_gap hn hm h.1 x
    rw [d.reflect_low m] at hh
    rw [d.reflect_low n (x - _),abs_of_nonneg (sub_nonneg.mpr he),
      show d.w n - (x - (d.w m - d.w n)) = d.w m - x by ring]
    have ht := d.high_gap hm hn h.2 (d.w m - x)
    omega
  rw [abs_of_nonpos (sub_nonpos.mpr he),d.reflect_low n x]
  have hh := d.high_gap hn hm h.1 (d.w n - x)
  have ht := d.low_gap hm hn h.2 (x - -(d.w m - d.w n))
  rw [d.reflect_low m, show d.w m - (x - -(d.w m - d.w n)) = d.w n - x by ring] at ht
  omega

lemma ratio {r : ℝ} (hn : 0 < n) (hm : 0 < m) (h : Interlock n m) (ht : d.Triple r n) :
    |d.w m - d.w n| ≤ r := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hw⟩ := ht
  have ha' := Nat.pos_of_dvd_of_pos ha hn
  have hb' := ha'.trans hab
  have hc' := hb'.trans hbc
  have h₁ := (d.w_lt ha' hb').mpr hab
  have h₂ := (d.w_lt hb' hc').mpr hbc
  by_contra! he
  let T := d.low n (d.w c - |d.w m - d.w n|)
  have hg : (d.low n (d.w c)).card ≤ T.card + 2 := d.shift_gap hn hm h _
  have hd : Disjoint T {a,b,c} := by
    apply disjoint_left.mpr
    intro u hu hq
    have hu' : d.w u ≤ d.w c - |d.w m - d.w n| := (mem_filter.mp hu).2
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> linarith
  have hs : T ∪ {a,b,c} ⊆ d.low n (d.w c) := by
    intro u hu
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨hu,hh⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hu,by linarith [abs_nonneg (d.w m - d.w n)]⟩
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp only [low,mem_filter,Nat.mem_divisors] <;>
      exact ⟨⟨by assumption,hn.ne'⟩,by linarith⟩
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd,show ({a,b,c} : PS).card = 3 by
    simp [hab.ne,hbc.ne,(hab.trans hbc).ne]] at hh
  omega

end Scale

lemma no_common_first (h : Interlock n m) {p : ℕ} (hp : 1 < p) (ha : p ∣ n)
    (hb : p ∣ m) (hn : p < n) : False := by
  suffices ∀ z : ℕ, p < z → z ∣ n ∨ z ∣ m → False from this n hn (.inl dvd_rfl)
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz hd
    rcases hd with hd|hd
    · obtain ⟨x,hx,hl,hu⟩ := h.1 p z ha hd hp hz
      exact ih x hu hl (.inr hx)
    obtain ⟨x,hx,hl,hu⟩ := h.2 p z hb hd hp hz
    exact ih x hu hl (.inl hx)

lemma first_order {P : ℕ} (h : Interlock n m) (hm : n ≤ m) (hn : P < n)
    (hpn : n.minFac ≤ P) (hr : m*P < n*(P+1)) : m.minFac < n.minFac := by
  have h0 : 0 < n := by omega
  have h₁ := Nat.minFac_dvd n
  have q₁ := Nat.minFac_prime (show n ≠ 1 from by
    intro hn'
    subst n
    simp at hpn
    omega)
  have ha := q₁.one_lt
  by_contra! he
  rcases he.eq_or_lt with he|he
  · exact no_common_first h ha h₁ (he.symm ▸ Nat.minFac_dvd m) (by omega)
  have hc : n / n.minFac * n.minFac = n := Nat.div_mul_cancel h₁
  have hd : 1 < n / n.minFac := by
    by_contra! hz
    nlinarith
  obtain ⟨z,hz,hl,hu⟩ := h.1 (n/n.minFac) n (Nat.div_dvd_of_dvd h₁) dvd_rfl hd
    (Nat.div_lt_self h0 ha)
  have hzm : z * (m / z) = m := Nat.mul_div_cancel' hz
  have hdiv : 1 < m / z := by
    by_contra! hz'
    nlinarith
  have hl' := Nat.minFac_le_of_dvd hdiv (Nat.div_dvd_of_dvd hz)
  have hpow : n * (n.minFac + 1) ≤ m * n.minFac := by
    calc
      _ ≤ n * (m / z) := Nat.mul_le_mul_left _ (by omega)
      _ = (n / n.minFac * (m/z)) * n.minFac := by
        rw [mul_right_comm, hc]
      _ ≤ (z * (m/z)) * n.minFac := by gcongr
      _ = _ := by rw [hzm]
  nlinarith [Nat.mul_le_mul (show m - n ≤ m - n by omega) hpn]

lemma more_divisors (h : Interlock n m) (hm : n < m)
    (hn : 1 < n) (hf : m.minFac < n.minFac) :
    n.divisors.card < m.divisors.card := by
  let A := n.divisors.erase 1
  let B := m.divisors.erase 1
  have hn' : n ≠ 0 := by omega
  have hm' : m ≠ 0 := by omega
  have h₁ := card_erase_add_one (show 1 ∈ n.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,hn'⟩)
  have h₂ := card_erase_add_one (show 1 ∈ m.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,hm'⟩)
  have h₃ := card_erase_add_one (show m ∈ B from mem_erase.mpr
    ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_rfl,hm'⟩⟩)
  have hf' := (Nat.minFac_prime (show m ≠ 1 by omega)).one_lt
  have hle := Nat.le_of_dvd (show 0 < n by omega) (Nat.minFac_dvd n)
  have h₄ := card_erase_add_one (show m.minFac ∈ B.erase m from mem_erase.mpr
    ⟨by omega,mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨Nat.minFac_dvd m,hm'⟩⟩⟩)
  have hg : A.card ≤ ((B.erase m).erase m.minFac).card + 1 := by
    apply gap_card
    intro a ha b hb hab
    obtain ⟨he,ha⟩ := mem_erase.mp ha
    have hpos := Nat.pos_of_mem_divisors ha
    have ha' := (Nat.mem_divisors.mp ha).1
    have hb' := (Nat.mem_divisors.mp (mem_of_mem_erase hb)).1
    have hle' := Nat.le_of_dvd (show 0 < n by omega) hb'
    have hle'' := Nat.minFac_le_of_dvd (by omega : 2 ≤ a) ha'
    obtain ⟨c,hc,hl,hu⟩ := h.1 a b ha' hb' (by omega) hab
    exact ⟨c,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_erase.mpr
        ⟨by omega,Nat.mem_divisors.mpr ⟨hc,hm'⟩⟩⟩⟩,hl,hu⟩
  unfold A B at *
  omega

lemma one_square {P : ℕ} (h : Interlock n m) (hm : n ≤ m) (hn : P < n)
    (hpn : n.minFac ≤ P) (hr : m*P < n*(P+1)) :
    (∃ a : ℕ, n = a*a) ∨ (∃ a : ℕ, m = a*a) := by
  have ho := first_order h hm hn hpn hr
  have hh : n < m := lt_of_le_of_ne hm (fun he => by rw [he] at ho; omega)
  have hn' : 1 < n := by
    have hp := Nat.minFac_pos n
    omega
  have hg := more_divisors h hh hn' ho
  have hl := count_gap h.2 (by omega) (by omega)
  by_contra! he
  obtain ⟨a,ha⟩ := even_count (n := n) (by push Not; exact he.1)
  obtain ⟨b,hb⟩ := even_count (n := m) (by push Not; exact he.2)
  omega

def Balanced (K n : ℕ) : Prop :=
  ∃ a b : ℕ, n = a*b ∧ a ≤ K*b ∧ b ≤ K*a

lemma balanced_sq {K : ℕ} (h : 1 ≤ K) (hn : ∃ a : ℕ, n = a*a) : Balanced K n := by
  obtain ⟨a,rfl⟩ := hn
  exact ⟨a,a,rfl,Nat.le_mul_of_pos_left _ h,Nat.le_mul_of_pos_left _ h⟩

lemma balanced_of_square {P : ℕ} (hp : 1 ≤ P) (h : Interlock n m)
    (hpm : m.minFac ≤ P) (hm : P < m) (hmn : m < 2*n) (hnm : n < 2*m)
    (hs : ∃ a : ℕ, m = a*a) : Balanced (2*P*P) n := by
  obtain ⟨a,rfl⟩ := hs
  have ha : 1 < a := by by_contra! he; nlinarith
  let p := (a*a).minFac
  have hp' : Nat.Prime p := Nat.minFac_prime (by omega)
  have hd := hp'.dvd_mul.mp (Nat.minFac_dvd (a*a))
  have he : p ∣ a := hd.elim id id
  obtain ⟨u,hu,hl,hr⟩ := h.2 a (a*p) (dvd_mul_right ..) (mul_dvd_mul dvd_rfl he) ha
    (by nlinarith [hp'.one_lt])
  obtain ⟨v,rfl⟩ := hu
  have h₁ : u*u ≤ (2*P*P)*(u*v) := by
    calc
      u*u ≤ a*P * (a*P) := Nat.mul_le_mul (hr.le.trans (Nat.mul_le_mul_left _ hpm))
        (hr.le.trans (Nat.mul_le_mul_left _ hpm))
      _ = (a*a)*P*P := by ring
      _ ≤ (2*(u*v))*P*P := by gcongr
      _ = _ := by ring
  have h₂ : u*v ≤ u*((2*P*P)*u) := by
    calc
      _ ≤ 2*(a*a) := hnm.le
      _ ≤ 2*(u*u) := by gcongr
      _ = u*(2*u) := by ring
      _ ≤ _ := by gcongr; nlinarith
  refine ⟨u,v,rfl,?_,Nat.le_of_mul_le_mul_left h₂ (by omega)⟩
  rw [mul_left_comm (2*P*P) u v] at h₁
  exact Nat.le_of_mul_le_mul_left h₁ (by omega)

namespace Scale
variable (d : Scale)
def tol (P : ℕ) := (d.w (P+1) - d.w P) / 2

lemma tol_pos {P : ℕ} (hp : 0 < P) : 0 < d.tol P :=
  half_pos (sub_pos.mpr ((d.w_lt hp (Nat.succ_pos P)).mpr (Nat.lt_succ_self P)))

lemma small_ratio {P : ℕ} (hp : 0 < P) (hn : 0 < n) (hm : 0 < m)
    (he : d.w m - d.w n ≤ d.tol P) : m*P < n*(P+1) := by
  apply (d.w_lt (Nat.mul_pos hm hp) (Nat.mul_pos hn (Nat.succ_pos P))).mp
  rw [d.w_mul hm hp,d.w_mul hn (Nat.succ_pos P)]
  have hh := d.tol_pos hp
  unfold tol at *
  linarith

lemma consequence {P : ℕ} (hp : 0 < P) (hb : 2*P < n)
    (hsmall : ∃ a : ℕ, 0 < a ∧ a ≤ P ∧ a ∣ n ∧ d.Triple 1 a)
    (hclose : d.Triple (d.tol P) n) (hs : Separable n) : Balanced (2*P*P) n := by
  obtain ⟨hn,m,hm,h⟩ := hs
  obtain ⟨a,ha,haP,han,b,c,e,hb',hc,he,hbc,hce,_⟩ := hsmall
  have hbp := Nat.pos_of_dvd_of_pos hb' ha
  have heP := (Nat.le_of_dvd ha he).trans haP
  obtain ⟨q,hq,hcq,hqe⟩ := h.1 c e (hc.trans han) (he.trans han) (by omega) hce
  have hpn : n.minFac ≤ P := (Nat.minFac_le_of_dvd (by omega : 2 ≤ c) (hc.trans han)).trans
    (by omega)
  have hpm : m.minFac ≤ P := (Nat.minFac_le_of_dvd (by omega : 2 ≤ q) hq).trans (by omega)
  have hr := abs_le.mp (d.ratio hn hm h hclose)
  have h₁ := d.small_ratio hp hn hm hr.2
  have h₂ := d.small_ratio hp hm hn (by linarith)
  have he₁ : m < 2*n := by nlinarith
  have he₂ : n < 2*m := by nlinarith
  have ho : (∃ a : ℕ, n = a*a) ∨ (∃ a : ℕ, m = a*a) := by
    rcases le_total n m with hl|hl
    · exact one_square h hl (by omega) hpn h₁
    exact (one_square h.symm hl (by omega) hpm h₂).symm
  exact ho.elim (balanced_sq (by nlinarith))
    (balanced_of_square hp h hpm (by omega) he₁ he₂)

end Scale
end ErdosHall
