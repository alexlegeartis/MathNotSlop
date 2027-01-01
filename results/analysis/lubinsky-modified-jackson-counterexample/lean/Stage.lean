import Continuity
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

structure GoodWeight where
  w : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  even : ∀ x, w (-x)=w x
  pos : ∀ x, 0<w x
  bound : ∀ x, w x≤G x
  center : ∀ x, x^2≤1 → w x=G x

def base : GoodWeight := ⟨G,G_smooth,G_even,G_pos,fun _ => le_rfl,fun _ _ => rfl⟩

def update (W : GoodWeight) (j : ℕ) {e : ℝ} (he : 0<e) (he₁ : e≤1) : GoodWeight where
  w := weight W.w j e
  smooth := W.smooth.mul (factor_smooth j e)
  even x := by simp [weight,W.even,factor_even]
  pos x := mul_pos (W.pos _) (he.trans_le (factor_bounds j e x he.le he₁).1)
  bound x := (mul_le_of_le_one_right (W.pos x).le (factor_bounds j e x he.le he₁).2).trans (W.bound x)
  center x hx := by
    have hh : x^2≤B j-1 := by
      unfold B
      have h : 0≤(j:ℝ) := Nat.cast_nonneg _
      nlinarith
    simp [weight,factor_left hh,W.center x hx]

def stagedWitness (W : GoodWeight) (j : ℕ) (e : ℝ) : ℝ → ℝ :=
  witness j (aa W.w j e) (cc W.w j e)

structure StageParams (W : GoodWeight) (j : ℕ) where
  e : ℝ
  epos : 0<e
  ele : e≤1
  a : ℝ
  apos : 0<a
  K : ℝ
  Kpos : 0<K
  acentral : a≤|aa W.w j e|
  bounded : ∀ x, |stagedWitness W j e x|≤K
  derivative : ∀ x, |deriv (stagedWitness W j e) x * weight W.w j e x| ≤
    (a^2/(((j:ℝ)+1)*K))*G x

theorem stage_exists (W : GoodWeight) (j : ℕ) : Nonempty (StageParams W j) := by
  obtain ⟨δ,K,a,hδ,hK,ha,hbounds⟩ := near_coefficients W.w W.smooth.continuous W.pos j
  obtain ⟨C,hC,h0,hi⟩ := bounds_deriv j
  let L : ℝ := ((j:ℝ)+1)*K
  have hL : 0<L := by dsimp [L]; positivity
  let e := min (δ/2) (min 1 (a^2/(L*C*K)))
  have he : 0<e := by dsimp [e]; positivity
  have heδ : |e|<δ := by
    rw [abs_of_pos he]
    exact (min_le_left _ _).trans_lt (by linarith)
  have he₁ : e≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε : e≤a^2/(L*C*K) := (min_le_right _ _).trans (min_le_right _ _)
  have hprod : 0<L*C*K := by positivity
  have hmul := (le_div_iff₀ hprod).mp hε
  have hmul' : e*C*K≤a^2/L := (le_div_iff₀ hL).mpr (by nlinarith only [hmul])
  obtain ⟨hcf,hac⟩ := hbounds e heδ
  refine ⟨⟨e,he,he₁,a,ha,K,hK,hac,fun x => (witness_bound _ _ _ _).trans hcf,?_⟩⟩
  intro x
  have hder : |deriv (stagedWitness W j e) x|≤C*coeffBound W.w j e :=
    witness_deriv_bound j _ _ x C hC.le (h0 x) (fun i => hi i x)
  have hderK : |deriv (stagedWitness W j e) x|≤C*K :=
    hder.trans (mul_le_mul_of_nonneg_left hcf hC.le)
  by_cases hz : deriv (stagedWitness W j e) x=0
  · rw [hz,zero_mul,abs_zero]
    exact mul_nonneg (div_nonneg (sq_nonneg _) hL.le) (G_pos x).le
  · have hm : mask j x=1 := witness_mask j _ _ x hz
    have hw : weight W.w j e x=W.w x*e := by simp [weight,factor,hm]
    rw [abs_mul,hw,abs_of_pos (mul_pos (W.pos x) he)]
    calc
      _ ≤ C*K*(W.w x*e) := mul_le_mul_of_nonneg_right hderK (mul_nonneg (W.pos x).le he.le)
      _ ≤ C*K*(G x*e) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (W.bound x) he.le) (mul_nonneg hC.le hK.le)
      _ = (e*C*K)*G x := by ring
      _ ≤ (a^2/(((j:ℝ)+1)*K))*G x := mul_le_mul_of_nonneg_right hmul' (G_pos x).le

noncomputable def chooseStage (W : GoodWeight) (j : ℕ) : StageParams W j :=
  Classical.choice (stage_exists W j)

noncomputable def Ws : ℕ → GoodWeight
  | 0 => base
  | j+1 => update (Ws j) j (chooseStage (Ws j) j).epos (chooseStage (Ws j) j).ele

def SP (j : ℕ) := chooseStage (Ws j) j
def Fj (j : ℕ) := stagedWitness (Ws j) j (SP j).e

theorem Ws_succ (j : ℕ) (x : ℝ) :
    (Ws (j+1)).w x = weight (Ws j).w j (SP j).e x := rfl
theorem Ws_stable {n m : ℕ} (h : n≤m) (x : ℝ) (hx : x^2≤B n-1) :
    (Ws m).w x=(Ws n).w x := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [Ws_succ,weight,factor_left (show x^2≤B k-1 from by linarith [B_mono hnk]),mul_one,ih]

theorem B_ge_nat (j : ℕ) : (j:ℝ)+1<B j-1 := by
  have hj : 0≤(j:ℝ) := Nat.cast_nonneg _
  unfold B
  nlinarith

theorem exists_large_B (x : ℝ) : ∃ n : ℕ, x^2<B n-1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
  exact ⟨n,hn.trans (by linarith [B_ge_nat n])⟩

def idx (x : ℝ) : ℕ := Classical.choose (exists_large_B x)
theorem idx_prop (x : ℝ) : x^2<B (idx x)-1 := Classical.choose_spec (exists_large_B x)
def Wfinal (x : ℝ) : ℝ := (Ws (idx x)).w x

theorem Wfinal_eq (n : ℕ) (x : ℝ) (h : x^2≤B n-1) :
    Wfinal x=(Ws n).w x := by
  unfold Wfinal
  rcases le_total n (idx x) with h' | h'
  · exact Ws_stable h' x h
  · exact (Ws_stable h' x (idx_prop x).le).symm

theorem Wfinal_smooth : ContDiff ℝ (⊤ : ℕ∞) Wfinal := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n,hn⟩ := exists_large_B x
  have hco : ContinuousAt (fun y : ℝ => y^2) x := (continuous_id.pow 2).continuousAt
  have heq : Wfinal =ᶠ[𝓝 x] (Ws n).w := by
    filter_upwards [hco.eventually_lt continuousAt_const hn] with y hy
    exact Wfinal_eq n y hy.le
  exact (Ws n).smooth.contDiffAt.congr_of_eventuallyEq heq

theorem Wfinal_pos (x : ℝ) : 0<Wfinal x := (Ws (idx x)).pos _
theorem Wfinal_bound (x : ℝ) : Wfinal x≤G x := (Ws (idx x)).bound _
theorem Wfinal_center (x : ℝ) (h : x^2≤1) : Wfinal x=G x := (Ws (idx x)).center x h
theorem Wfinal_even (x : ℝ) : Wfinal (-x)=Wfinal x := by
  obtain ⟨n,hn⟩ := exists_large_B x
  rw [Wfinal_eq n (-x) (by simpa using hn.le),Wfinal_eq n x hn.le,(Ws n).even]

theorem Fj_smooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Fj j) := witness_smooth _ _ _
theorem Fj_compact (j : ℕ) : HasCompactSupport (Fj j) := witness_compact _ _ _
theorem Fj_even (j : ℕ) (x : ℝ) : Fj j (-x)=Fj j x := witness_even _ _ _ _
theorem Fj_small (j : ℕ) {x : ℝ} (hx : x^2≤1) : Fj j x=aa (Ws j).w j (SP j).e :=
  witness_small _ _ _ hx
theorem Fj_far (j : ℕ) {x : ℝ} (hx : D j≤x^2) : Fj j x=0 := witness_far _ _ _ hx

theorem Fj_deriv_far (j : ℕ) {x : ℝ} (hx : D j<x^2) : deriv (Fj j) x=0 := by
  have hc : ContinuousAt (fun y : ℝ => y^2) x := (continuous_id.pow 2).continuousAt
  have H : Fj j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuousAt_const.eventually_lt hc hx] with y hy
    exact Fj_far j hy.le
  rw [H.deriv_eq,deriv_const]

theorem frozen_weight {j : ℕ} {x : ℝ} (h : x^2≤D j) :
    Wfinal x=weight (Ws j).w j (SP j).e x := by
  rw [Wfinal_eq (j+1) x (by linarith [D_step j]),Ws_succ]

theorem frozen_moment (j : ℕ) (k : Fin (j+1)) :
    moment Wfinal (Fj j) k.val=0 := by
  have h := witness_moment_zero (Ws j).smooth.continuous j (SP j).e k
  change moment (weight (Ws j).w j (SP j).e) (Fj j) k.val=0 at h
  unfold moment at *
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hh : x^2≤D j
  · rw [frozen_weight hh]
  · have hz := Fj_far j (le_of_not_ge hh)
    simp [hz]

theorem final_witness_bound (j : ℕ) (x : ℝ) : |Fj j x|≤(SP j).K := (SP j).bounded x
theorem final_derivative_bound (j : ℕ) (x : ℝ) :
    |deriv (Fj j) x*Wfinal x|≤
      ((SP j).a^2/(((j:ℝ)+1)*(SP j).K))*G x := by
  by_cases hh : x^2≤D j
  · rw [frozen_weight hh]
    exact (SP j).derivative x
  · rw [Fj_deriv_far j (lt_of_not_ge hh),zero_mul,abs_zero]
    have ha := (SP j).apos
    have hK := (SP j).Kpos
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (G_pos x).le

end
end Jackson
