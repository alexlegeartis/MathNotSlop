import Concentrate
import Mathlib.Analysis.Real.Pi.Bounds
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def centralOffset (P : ℕ→DLaw ℕ) (m : ℕ→ℕ) (n : ℕ) : ℝ :=
  ((m n:ℝ)-(n:ℝ)*meanR (P n))/Real.sqrt n

def LLTConstant (p : DLaw ℕ) (g : ℕ) : ℝ := (g:ℝ)/Real.sqrt (2*Real.pi*varianceR p)

/-- The known lattice triangular-array local CLT, Janson v1 Lemma 13.1
    and Remark 13.2, with a sample size asymptotic to n (reindexing the
    usual n-term statement). All scope is for one-dimensional sums,
    never for records, conditioned extremes or order statistics. -/
def LLTPrior : Prop :=
  ∀ (P : ℕ→DLaw ℕ) (p : DLaw ℕ) (g : ℕ),RegularRows P p g →
  ∀ (N m : ℕ→ℕ),Tendsto (fun n=>(N n:ℝ)/(n:ℝ)) atTop (𝓝 1) →
    (∀ n,g∣m n) →
    Tendsto (fun n=>((m n:ℝ)-(N n:ℝ)*meanR (P n))/Real.sqrt n) atTop (𝓝 0) →
    Tendsto (fun n : ℕ=>Real.sqrt n*(sumMass (P n) (N n) (m n)).toReal) atTop (𝓝 (LLTConstant p g))

theorem LLTConstant_pos {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g) : 0<LLTConstant p g :=
  div_pos (by exact_mod_cast R.span.1) (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) R.variance_pos))

theorem size_same : Tendsto (fun n : ℕ=>(n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']

theorem size_bounded_delete (L : ℕ→ℕ) (B : ℕ) (h : ∀ n,L n≤B) :
    Tendsto (fun n : ℕ=>((n-L n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  have Hlim : Tendsto (fun n : ℕ=>1-(B:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have Hd : Tendsto (fun n : ℕ => (B:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub Hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hlim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (B:ℕ)] with n hn
    have Hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [Nat.cast_sub ((h n).trans hn.le)]
    rw [sub_div,div_self Hn.ne']
    have E : (L n:ℝ)/(n:ℝ)≤(B:ℝ)/(n:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast h n) Hn.le
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    simpa using (show ((n-L n:ℕ):ℝ)≤n by exact_mod_cast Nat.sub_le n (L n))

theorem low_baseline_central {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (m : ℕ→ℕ) (hc : Tendsto (centralOffset P m) atTop (𝓝 0)) :
    Tendsto (centralOffset (lowRows P K hK) m) atTop (𝓝 0) := by
  have H := hc.add (mean_shift_zero R hK)
  have E : ∀ᶠ n in atTop, centralOffset P m n+Real.sqrt n*(meanR (P n)-meanR (lowRows P K hK n))=
    centralOffset (lowRows P K hK) m n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold centralOffset
    have Hn : (0:ℝ)<n := by exact_mod_cast hn
    have s0 := (Real.sqrt_pos.mpr Hn).ne'
    field_simp
    rw [Real.sq_sqrt Hn.le]
    ring
  simpa using H.congr' E

theorem low_scaled_bound {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (B : ℕ) :
    Tendsto (fun n : ℕ=>(B:ℝ)*meanR (lowRows P K hK n)/Real.sqrt n) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := low_mean_bounded R hK
  have Hlim : Tendsto (fun n : ℕ=>(B:ℝ)*C/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_nat_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hlim
  · exact Eventually.of_forall (fun n=>div_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (Real.sqrt_nonneg _))
  · filter_upwards [h] with n hn
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (Real.sqrt_nonneg _)

def recOffset (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (n l z : ℕ) : ℝ :=
  ((z:ℝ)-((n-l:ℕ):ℝ)*meanR (lowRows P K hK n))/Real.sqrt n

def recMassNorm (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (n l z : ℕ) : ℝ :=
  Real.sqrt n*(sumMass (lowRows P K hK n) (n-l) z).toReal

theorem uniform_deleted_LLT (hLLT : LLTPrior) {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n)
    (hc : Tendsto (centralOffset P m) atTop (𝓝 0))
    (B : ℕ) (eps : ℕ→ℝ) (he : Tendsto eps atTop (𝓝 0)) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ l z : ℕ,l≤B → g∣z →
      |recOffset P K hK n l z|≤eps n → |recMassNorm P K hK n l z-LLTConstant p g|<δ := by
  let S : ℕ→(ℕ×ℕ)→Prop := fun n x=>x.1≤B ∧ g∣x.2
  let off := fun n (x:ℕ×ℕ)=>recOffset P K hK n x.1 x.2
  let mass := fun n (x:ℕ×ℕ)=>recMassNorm P K hK n x.1 x.2
  let base := fun n=>(0,m n)
  have hb : ∀ n,S n (base n) := fun n=>⟨Nat.zero_le B,hdiv n⟩
  have hz : Tendsto (fun n=>off n (base n)) atTop (𝓝 0) := by
    exact (low_baseline_central R hK m hc).congr (by intro n; simp [off,base,recOffset,centralOffset])
  have llt (f : ℕ→ℕ×ℕ) (hf : ∀ n,S n (f n)) (ht : Tendsto (fun n=>off n (f n)) atTop (𝓝 0)) :
      Tendsto (fun n=>mass n (f n)) atTop (𝓝 (LLTConstant p g)) :=
    hLLT _ _ _ (low_regular R hK) (fun n=>n-(f n).1) (fun n=>(f n).2)
      (size_bounded_delete _ B (fun n=>(hf n).1)) (fun n=>(hf n).2) ht
  filter_upwards [window_uniform S off mass eps _ he base hb hz llt δ hδ] with n hn
  intro l z hl hz ho
  exact hn (l,z) ⟨hl,hz⟩ ho

end
end Janson

