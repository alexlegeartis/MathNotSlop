import Reflection
import Greedy

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

/-- VI's superseparated clock extraction, with the initial cut added. -/
theorem separatedClock (C : Clock) :
    ∃ N : ℕ→ℕ, N 0=0 ∧ StrictMono N ∧ ∀ j : ℕ,
      ((j:ℝ)+2)^2*(C.H (N j)+1)<C.H (N (j+1)) := by
  have step (k n : ℕ) : ∃ m : ℕ, n<m ∧ ((k:ℝ)+2)^2*(C.H n+1)<C.H m :=
    ((eventually_gt_atTop n).and (C.top.eventually (eventually_gt_atTop (((k:ℝ)+2)^2*(C.H n+1))))).exists
  choose nextN hn using step
  let N : ℕ→ℕ := Nat.rec 0 nextN
  exact ⟨N,rfl,strictMono_nat_of_lt_succ (fun k => (hn k (N k)).1),fun k => (hn k (N k)).2⟩

theorem block_exists (N : ℕ→ℕ) (hN : StrictMono N) (i : ℕ) :
    ∃ j, i<N (j+1) := ⟨i, (Nat.lt_succ_self i).trans_le (hN.id_le (i+1))⟩

def blockIndex (N : ℕ→ℕ) (hN : StrictMono N) (i : ℕ) : ℕ :=
  Nat.find (block_exists N hN i)

theorem blockIndex_eq (N : ℕ→ℕ) (hN : StrictMono N) {i j : ℕ}
    (h1 : N j ≤ i) (h2 : i < N (j+1)) : blockIndex N hN i=j := by
  have hle : blockIndex N hN i≤j := Nat.find_min' (block_exists N hN i) h2
  apply le_antisymm hle
  by_contra! h
  have hpos : i<N (blockIndex N hN i+1) := Nat.find_spec (block_exists N hN i)
  have hh := hN.monotone (show blockIndex N hN i+1≤j by omega)
  omega

def target (a b : ℝ) (j : ℕ) := if j%2=0 then a else b

def blockSeq (N : ℕ→ℕ) (hN : StrictMono N) (a b : ℝ) : ℕ→ℝ :=
  fun i => target a b (blockIndex N hN i)

theorem target_bounds {a b : ℝ} (hab : a≤b) (j : ℕ) : a≤target a b j ∧ target a b j≤b := by
  unfold target; split <;> simp [hab]

theorem block_seq_bounds (N : ℕ→ℕ) (hN : StrictMono N) {a b : ℝ} (hab : a≤b) (i : ℕ) :
    a≤blockSeq N hN a b i ∧ blockSeq N hN a b i≤b :=
  target_bounds hab _

theorem block_seq_unit (N : ℕ→ℕ) (hN : StrictMono N) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    UnitSeq (blockSeq N hN a b) := fun i =>
  ⟨ha.trans (block_seq_bounds N hN hab i).1,(block_seq_bounds N hN hab i).2.trans hb⟩

theorem cum_target_global (C : Clock) (h0 : C.H 0=0) (c : ℕ→ℝ) {a b : ℝ}
    (hc : ∀ i, a≤c i ∧ c i≤b) (n : ℕ) :
    a*C.H n≤cum C c n ∧ cum C c n≤b*C.H n := by
  have hsum : (∑ i∈range n,step C i)=C.H n := by simpa [h0] using sum_step C n
  rw [← hsum]
  rw [mul_sum,mul_sum]
  constructor <;> apply sum_le_sum <;> intro i _
  · nlinarith [mul_le_mul_of_nonneg_right (hc i).1 (step_pos C i).le]
  · nlinarith [mul_le_mul_of_nonneg_right (hc i).2 (step_pos C i).le]

theorem target_block_dev (C : Clock) (h0 : C.H 0=0) (N : ℕ→ℕ) (hN : StrictMono N)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) {j n : ℕ}
    (hn1 : N j≤n) (hn2 : n≤N (j+1)) :
    |cum C (blockSeq N hN a b) n-target a b j*C.H n|≤C.H (N j) := by
  let c := blockSeq N hN a b
  let v := target a b j
  have hc : UnitSeq c := block_seq_unit N hN ha hab hb
  have hv : v∈Icc (0:ℝ) 1 :=
    ⟨ha.trans (target_bounds hab j).1,(target_bounds hab j).2.trans hb⟩
  have he : cum C c n-cum C c (N j)=v*(C.H n-C.H (N j)) := by
    change (∑ i∈range n,step C i*c i)-(∑ i∈range (N j),step C i*c i)=_
    rw [← sum_Ico_eq_sub _ hn1]
    have hsum : (∑ i∈Finset.Ico (N j) n,step C i*c i)=
        ∑ i∈Finset.Ico (N j) n,v*step C i := by
      apply sum_congr rfl
      intro i hi
      have hh := Finset.mem_Ico.mp hi
      have heq : blockIndex N hN i=j := blockIndex_eq N hN hh.1 (hh.2.trans_le hn2)
      dsimp [c,blockSeq,v]
      rw [heq]; ring
    rw [hsum,← mul_sum,sum_Ico_eq_sub _ hn1,sum_step,sum_step]
    ring
  change |cum C c n-v*C.H n|≤C.H (N j)
  have hdiff : cum C c n-v*C.H n=cum C c (N j)-v*C.H (N j) := by linarith
  rw [hdiff,abs_le]
  have hcum0 := cum_nonneg C c hc (N j)
  have hcum1 := cum_le C c hc (N j)
  constructor <;> nlinarith [mul_nonneg hv.1 (C.nonneg (N j)),
    mul_le_of_le_one_left (C.nonneg (N j)) hv.2]

theorem rounded_block_dev (C : Clock) (h0 : C.H 0=0) (N : ℕ→ℕ) (hN : StrictMono N)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) (z : ℕ→ℝ)
    (hz : ∀ n, |cum C z n-cum C (blockSeq N hN a b) n|≤1)
    {j n : ℕ} (hn : 0<n) (hn1 : N j≤n) (hn2 : n≤N (j+1)) :
    |ordinary C z n-target a b j|≤(C.H (N j)+1)/C.H n := by
  have he : cum C z n-target a b j*C.H n =
      (cum C z n-cum C (blockSeq N hN a b) n)+
      (cum C (blockSeq N hN a b) n-target a b j*C.H n) := by ring
  have htri := abs_add_le (cum C z n-cum C (blockSeq N hN a b) n)
    (cum C (blockSeq N hN a b) n-target a b j*C.H n)
  have hh := target_block_dev C h0 N hN ha hab hb hn1 hn2
  have hpos := clock_pos_ne_zero C hn
  have hrew : ordinary C z n-target a b j =
      (cum C z n-target a b j*C.H n)/C.H n := by
    unfold ordinary
    field_simp [hpos.ne']
  rw [hrew,abs_div,abs_of_pos hpos,he]
  exact div_le_div_of_nonneg_right (by linarith [hz n]) hpos.le

theorem blocks_plateau (C : Clock) (h0 : C.H 0=0) (N : ℕ→ℕ) (hN : StrictMono N)
    (hsep : ∀ j : ℕ, ((j:ℝ)+2)^2*(C.H (N j)+1)<C.H (N (j+1)))
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) (z : ℕ→ℝ)
    (hz : ∀ n, |cum C z n-cum C (blockSeq N hN a b) n|≤1)
    (off : ℕ) (hoff : off≤1) : Plateau C z (target a b off) := by
  intro l hl u hul e he M hM
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (1/l) u) (max (1/(e*l)) M))
  let j := 2*k+off
  have hkj : (k:ℝ)≤(j:ℝ) := by exact_mod_cast (show k≤j by dsimp [j]; omega)
  have hjl : 1/l<(j:ℝ)+2 := (le_max_left _ _).trans (le_max_left _ _) |>.trans_lt (hk.trans_le (by linarith))
  have hju : u<(j:ℝ)+2 := (le_max_right _ _).trans (le_max_left _ _) |>.trans_lt (hk.trans_le (by linarith))
  have hje : 1/(e*l)<(j:ℝ)+2 := (le_max_left _ _).trans (le_max_right _ _) |>.trans_lt (hk.trans_le (by linarith))
  have hjM : M<(j:ℝ)+2 := (le_max_right _ _).trans (le_max_right _ _) |>.trans_lt (hk.trans_le (by linarith))
  have hj2 : 0<(j:ℝ)+2 := by positivity
  let y := ((j:ℝ)+2)*(C.H (N j)+1)
  have hy : M<y := by
    dsimp [y]
    nlinarith [mul_nonneg hj2.le (C.nonneg (N j))]
  have hy0 : 0<y := hM.trans hy
  refine ⟨y,hy,fun n hnl hnu => ?_⟩
  have hleft : C.H (N j)<l*y := by
    have hh := (div_lt_iff₀ hl).mp hjl
    dsimp [y]
    have hm := mul_lt_mul_of_pos_right hh (show 0<C.H (N j)+1 by positivity [C.nonneg (N j)])
    nlinarith
  have hright : u*y<C.H (N (j+1)) := by
    have hh := mul_lt_mul_of_pos_right hju hy0
    dsimp [y] at hh
    nlinarith [hsep j]
  have hn1 : N j≤n := by
    by_contra! hh
    have := C.mono hh
    linarith
  have hn2 : n≤N (j+1) := by
    by_contra! hh
    have := C.mono hh
    linarith
  have hn : 0<n := by
    by_contra! hn
    have hz : n=0 := by omega
    rw [hz,h0] at hnl
    exact (not_le_of_gt (mul_pos hl hy0)) hnl
  have hdev := rounded_block_dev C h0 N hN ha hab hb z hz hn hn1 hn2
  have htgt : target a b j=target a b off := by
    unfold target
    have hmod : j%2=off%2 := by dsimp [j]; omega
    rw [hmod]
  rw [htgt] at hdev
  apply hdev.trans
  apply (div_le_iff₀ (clock_pos_ne_zero C hn)).mpr
  have hj' := (div_lt_iff₀ (mul_pos he hl)).mp hje
  have hmul := mul_lt_mul_of_pos_right hj' (show 0<C.H (N j)+1 by positivity [C.nonneg (N j)])
  have hmul' := mul_le_mul_of_nonneg_left hnl he.le
  dsimp [y] at hmul'
  nlinarith

theorem rounded_global (C : Clock) (h0 : C.H 0=0) (c z : ℕ→ℝ) {a b : ℝ}
    (hc : ∀ i, a≤c i ∧ c i≤b) (hz : ∀ n, |cum C z n-cum C c n|≤1) :
    Lower atTop (ordinary C z) a ∧ Upper atTop (ordinary C z) b := by
  constructor <;> intro e he <;>
    filter_upwards [eventually_gt_atTop (0:ℕ),C.top.eventually (eventually_ge_atTop (1/e))] with n hn hlarge
  · have hh := abs_le.mp (hz n)
    have hcb := cum_target_global C h0 c hc n
    apply (le_div_iff₀ (clock_pos_ne_zero C hn)).mpr
    have h := (div_le_iff₀ he).mp hlarge
    nlinarith
  · have hh := abs_le.mp (hz n)
    have hcb := cum_target_global C h0 c hc n
    apply (div_le_iff₀ (clock_pos_ne_zero C hn)).mpr
    have h := (div_le_iff₀ he).mp hlarge
    nlinarith

/-- Arbitrary endpoint pair in any fine clock with increments at most one. -/
theorem realize_pair (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (hw : ∀ i,step C i≤1) (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    ∃ z : ℕ→ℝ, (∀ i,z i=0 ∨ z i=1) ∧
      liminf (ordinary C z) atTop=a ∧ limsup (ordinary C z) atTop=b ∧
      liminf (Delta C z) posZero=a ∧ limsup (Delta C z) posZero=b := by
  obtain ⟨N,hN0,hN,hsep⟩ := separatedClock C
  let c := blockSeq N hN a b
  have hc := block_seq_unit N hN ha hab hb
  obtain ⟨z,hbin,hz⟩ := ClockRound.greedy (step C) c (fun i => ⟨(step_pos C i).le,hw i⟩) hc
  change ∀ n, |cum C z n-cum C c n|≤1 at hz
  have hzu : UnitSeq z := by intro i; rcases hbin i with h|h <;> rw [h] <;> norm_num
  have hglobal := rounded_global C h0 c z (block_seq_bounds N hN hab) hz
  have hob : ∀ᶠ n in atTop, 0≤ordinary C z n ∧ ordinary C z n≤1 :=
    Eventually.of_forall (ordinary_bounds C z hzu)
  have hOb := (upper_iff hob).mp hglobal.2
  have hOa := (lower_iff hob).mp hglobal.1
  have hpa : Plateau C z a := by
    simpa [target] using blocks_plateau C h0 N hN hsep ha hab hb z hz 0 (by norm_num)
  have hpb : Plateau C z b := by
    simpa [target] using blocks_plateau C h0 N hN hsep ha hab hb z hz 1 (by norm_num)
  have hBu := plateau_suffices C h0 hf z hzu ⟨ha.trans hab,hb⟩ hpb
  have hB := ordinary_analytic_upper_le C h0 z hzu
  have hpb' := (plateau_reflect C h0 z a).mpr hpa
  have hAu := plateau_suffices C h0 hf (compl z) (compl_unit z hzu)
    (show 1-a∈Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr (hab.trans hb),by linarith⟩) hpb'
  have hDref := limsup_reflect (pos_eventually.mono fun t ht => Delta_bounds C z hzu t ht)
    (pos_eventually.mono fun t ht => Delta_bounds C (compl z) (compl_unit z hzu) t ht)
    (Delta_compl_tendsto C hf z hzu)
  rw [hDref] at hAu
  have hA := ordinary_analytic_lower_ge C h0 hf z hzu
  exact ⟨z,hbin,by linarith,by linarith,by linarith,by linarith⟩

theorem logarithmic_realize (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    let C := actualClock (-1) le_rfl
    ∃ z : ℕ→ℝ, (∀ i,z i=0 ∨ z i=1) ∧
      liminf (ordinary C z) atTop=a ∧ limsup (ordinary C z) atTop=b ∧
      liminf (Delta C z) posZero=a ∧ limsup (Delta C z) posZero=b := by
  dsimp only
  apply realize_pair (actualClock (-1) le_rfl) (by simp [actualClock,H])
    (actual_near_and_fine (-1) le_rfl).2 _ a b ha hab hb
  intro i
  rw [step_actual,weight,rpow_neg_one,← one_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])

end
end Density
