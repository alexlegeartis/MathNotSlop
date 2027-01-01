module
public import Deterministic
@[expose] public section
open Set Finset
namespace DH
noncomputable def newSegments (n : ℕ) : Finset Segment :=
  ((finite_segments_le n).subset (by intro s h; exact Nat.le_of_eq h : {s : Segment | s.stage=n}⊆_)).toFinset
theorem newSegments_mem (n : ℕ) (s : Segment) : s∈newSegments n ↔ s.stage=n := by simp [newSegments]
noncomputable def coeff (B : ℕ→Band) : Segment→ℝ
  | .vertical _ i _ => if i=0 then 1 else (B i).α
  | .bridge r => (B (testSide r)).β+1
theorem coeff_pos (B : ℕ→Band) (s : Segment) : 0<coeff B s := by
  cases s with
  | vertical n i hi =>
    simp only [coeff]
    split_ifs <;> linarith [alpha_ge (B i)]
  | bridge r => simp [coeff]; linarith [(B (testSide r)).beta_nonneg]

noncomputable def newBudget (B : ℕ→Band) (n : ℕ) : ℝ := ∑ s∈newSegments n,(coeff B s+1)
theorem newBudget_nonneg (B : ℕ→Band) (n : ℕ) : 0≤newBudget B n :=
  Finset.sum_nonneg fun s _=>by linarith [coeff_pos B s]

noncomputable def oldCount (B : ℕ→Band) (m : ℕ→ℝ) (n : ℕ) : ℕ :=
  ∑ s∈oldSegments n,lengths B m s

theorem lengths_local {B m m' s} (h : m s.stage=m' s.stage) :
    lengths B m s=lengths B m' s := by
  cases s <;> simp [lengths,target,Segment.stage] at h ⊢ <;> rw [h]

theorem oldCount_local {B m m' n} (h : ∀ k<n,m k=m' k) :
    oldCount B m n=oldCount B m' n := by
  apply Finset.sum_congr rfl
  intro s hs
  exact lengths_local (h _ ((oldSegments_mem _ _).mp hs))

noncomputable def ε (n : ℕ) : ℝ := (1/2)^ (n+3)
theorem ε_pos (n : ℕ) : 0<ε n := by unfold ε; positivity

noncomputable def chooseScale (B : ℕ→Band) (n : ℕ) (past : ℕ→ℝ) : ℝ :=
  let b:=B (testSide (n/3))
  (n:ℝ)+5+4*((n:ℝ)+1)*(oldCount B past n:ℝ)/ε n+
    2*newBudget B n/ε n+(if b.single then 0 else 2/b.β)+
    (if 1<b.α then 10/(b.α-1) else 0)
theorem x_parts (B : ℕ→Band) (n : ℕ) (past : ℕ→ℝ) :
    let b:=B (testSide (n/3))
    0≤4*((n:ℝ)+1)*(oldCount B past n:ℝ)/ε n ∧
    0≤2*newBudget B n/ε n ∧
    0≤(if b.single then 0 else 2/b.β) ∧
    0≤(if 1<b.α then 10/(b.α-1) else 0) := by
  dsimp only
  refine ⟨by have := ε_pos n; positivity,by have := ε_pos n; have := newBudget_nonneg B n; positivity,?_,?_⟩
  · split_ifs <;> have := (B (testSide (n/3))).beta_nonneg <;> positivity
  · split_ifs with h
    · exact div_nonneg (by norm_num) (sub_nonneg.mpr h.le)
    · exact le_rfl

noncomputable def scales (B : ℕ→Band) (n : ℕ) : ℝ :=
  Nat.strongRec (motive:=fun _=>ℝ) (fun n prev=>chooseScale B n (fun k=>if h:k<n then prev k h else 0)) n

theorem scales_eq (B : ℕ→Band) (n : ℕ) :
    scales B n=chooseScale B n (scales B) := by
  conv_lhs => unfold scales
  conv_lhs => rw [Nat.strongRec_eq]
  unfold chooseScale
  rw [oldCount_local (m':=scales B) (fun k hk=>by rw [dif_pos hk]; rfl)]

theorem scales_cond (B : ℕ→Band) : ScaleConditions B (scales B) := by
  constructor
  · intro n
    have hh := x_parts B n (scales B)
    rw [scales_eq]
    unfold chooseScale
    dsimp only at hh ⊢
    linarith only [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  · constructor
    · intro r hr
      let n:=3*r+1
      have hnr : n/3=r := by dsimp [n]; omega
      have hh := x_parts B n (scales B)
      have hm : 4≤scales B n := by
        rw [scales_eq]
        unfold chooseScale
        dsimp only at hh ⊢
        linarith [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,Nat.cast_nonneg (α:=ℝ) n]
      have hbig : 10/((B (testSide r)).α-1)<scales B n := by
        rw [scales_eq]
        unfold chooseScale
        dsimp only at hh ⊢
        rw [hnr,if_pos hr] at ⊢
        rw [hnr] at hh
        linarith [hh.1,hh.2.1,hh.2.2.1,Nat.cast_nonneg (α:=ℝ) n]
      have hp : 0<(B (testSide r)).α-1 := sub_pos.mpr hr
      have hprod := (div_lt_iff₀ hp).mp hbig
      have hs : scales B n≤(scales B n)^2 := by nlinarith
      have ht := mul_le_mul_of_nonneg_right hs hp.le
      change 10*(1/scales B n)^2<(B (testSide r)).α-1
      have hnz : scales B n≠0 := by linarith
      rw [div_pow,one_pow,mul_one_div]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    · intro r hr
      let n:=3*r+1
      have hnr : n/3=r := by dsimp [n]; omega
      have hh := x_parts B n (scales B)
      have hb : 0<(B (testSide r)).β := by
        have hne : (B (testSide r)).β≠0 := by
          intro h; exact Bool.false_ne_true (hr.symm.trans ((B (testSide r)).beta_zero.mpr h))
        exact lt_of_le_of_ne (B (testSide r)).beta_nonneg hne.symm
      have hbig : 2/(B (testSide r)).β≤scales B n := by
        rw [scales_eq]
        unfold chooseScale
        dsimp only at hh ⊢
        rw [hnr,hr] at ⊢
        rw [hnr] at hh
        simp only [Bool.false_eq_true,if_false] at ⊢
        linarith [hh.1,hh.2.1,hh.2.2.2,Nat.cast_nonneg (α:=ℝ) n]
      exact (div_le_iff₀ hb).mp hbig |>.trans_eq (mul_comm _ _)

theorem scales_old (B : ℕ→Band) (n : ℕ) :
    (oldCount B (scales B) n:ℝ)/( (scales B n)^4/(2*((n:ℝ)+1)))≤ε n/2 := by
  have hh := x_parts B n (scales B)
  have hx : 4≤scales B n := scale_ge (scales_cond B) _
  have hx' : 4*((n:ℝ)+1)*(oldCount B (scales B) n:ℝ)/ε n≤scales B n := by
    rw [scales_eq B n]
    unfold chooseScale
    dsimp only at hh ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) n,hh.2.1,hh.2.2.1,hh.2.2.2]
  have hpow : scales B n≤(scales B n)^4 := by
    calc
      _ = (scales B n)^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hp := ε_pos n
  have hprod := (div_le_iff₀ hp).mp (hx'.trans hpow)
  have hden : 0<(scales B n)^4/(2*((n:ℝ)+1)) := by positivity
  apply (div_le_iff₀ hden).mpr
  -- avoid rearranging through a dependent denominator with field_simp
  field_simp
  nlinarith

theorem target_upper {B m} (hm : ScaleConditions B m) (s : Segment) :
    target B m s≤coeff B s*(m s.stage)^8 := by
  cases s with
  | vertical => exact le_rfl
  | bridge r =>
    let x:=m (3*r+1)
    have hx : 4≤x := scale_ge hm _
    have hpow : x^7≤x^8 := pow_le_pow_right₀ (by linarith) (by decide)
    change (B (testSide r)).β*x^8+(B (testSide r)).σ*x^7≤((B (testSide r)).β+1)*x^8
    unfold Band.σ
    split_ifs <;> nlinarith [show 0≤x^7 by positivity]

theorem lengths_upper {B m} (hm : ScaleConditions B m) (s : Segment) :
    (lengths B m s:ℝ)≤(coeff B s+1)*(m s.stage)^8 := by
  have h₁ := (abs_le.mp (rounding hm s)).2
  have h₂ := target_upper hm s
  have hx : 1≤(m s.stage)^8 := one_le_pow₀ (by linarith [scale_ge hm s.stage])
  linarith

theorem scales_new (B : ℕ→Band) (n : ℕ) :
    ∑ s∈newSegments n,(lengths B (scales B) s:ℝ)/(scales B n)^12≤ε n/2 := by
  let x:=scales B n
  have hx : 4≤x := scale_ge (scales_cond B) _
  have hh := x_parts B n (scales B)
  have hbig : 2*newBudget B n/ε n≤x := by
    dsimp [x]
    rw [scales_eq B n]
    unfold chooseScale
    dsimp only at hh ⊢
    linarith [hh.1,hh.2.2.1,hh.2.2.2,Nat.cast_nonneg (α:=ℝ) n]
  have hpow : x≤x^4 := by calc
    _ = x^1 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hp:=ε_pos n
  have hprod := (div_le_iff₀ hp).mp (hbig.trans hpow)
  have hsum : ∑ s∈newSegments n,(lengths B (scales B) s:ℝ)≤newBudget B n*x^8 := by
    unfold newBudget
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s hs
    have h := lengths_upper (scales_cond B) s
    rw [(newSegments_mem _ _).mp hs] at h
    exact h
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  simp_rw [←div_eq_mul_inv]
  apply (div_le_iff₀ (show 0<x^12 by positivity)).mpr
  apply hsum.trans
  rw [show x^12=x^4*x^8 by ring]
  nlinarith [mul_le_mul_of_nonneg_right hprod (show 0≤x^8 by positivity)]

#print axioms DH.scales_cond
#print axioms DH.scales_old
#print axioms DH.scales_new
end DH
