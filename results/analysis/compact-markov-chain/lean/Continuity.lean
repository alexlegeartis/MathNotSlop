import Positivity
import TruncPair
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic
namespace CompactChain
open Filter Topology
noncomputable section

lemma root_truncU (i j:Color) (L:ℕ) (s:Option Data) :
  dot (rootVec i) (noise U j (trunc L s))=dot (rootVec i) (noise U j s) := by
  rw [root_noiseU,root_noiseU]
  rcases s with _|⟨l,x⟩
  · rfl
  cases l with
  | zero=>simp [trunc]
  | succ l=>by_cases h:l+1≤L <;> simp [trunc,h]
lemma root_truncV (i j:Color) (L:ℕ) (s:Option Data) :
  dot (rootVec i) (noise V j (trunc L s))=dot (rootVec i) (noise V j s) := by
  rw [root_noiseV,root_noiseV]
  rcases s with _|⟨l,x⟩
  · rfl
  cases l with
  | zero=>simp [trunc]
  | succ l=>by_cases h:l+1≤L <;> simp [trunc,h]
lemma tail_noise (i j:Color) (l k L:ℕ) (x:Point l) (y:Point k) (h:L<l ∨ L<k) :
  |dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨k,y⟩))|≤(3/64:ℝ)*rate L := by
  by_cases hmin:L≤min l k
  · exact (noise_bound_lk i j l k x y).trans (mul_le_mul_of_nonneg_left (rate_mono hmin) (by norm_num))
  · rw [dot_noise_far _ _ _ _ _ _ (by omega) (by omega) (by omega),abs_zero];exact mul_nonneg (by norm_num : (0:ℝ)≤3/64) (rate_nonneg L)
lemma noise_trunc (i j:Color) (s t:Option Data) (L:ℕ) :
  |dot (noise U i (trunc L s)) (noise V j (trunc L t))-
    dot (noise U i s) (noise V j t)| ≤(3/64:ℝ)*rate L := by
  rcases s with _|⟨l,x⟩ <;> rcases t with _|⟨k,y⟩
  · simp [trunc,noise]; exact rate_nonneg L
  · simp [trunc,noise]; exact rate_nonneg L
  · simp [trunc,noise]; exact rate_nonneg L
  · by_cases h₁:l≤L <;> by_cases h₂:k≤L
    · simp [trunc,h₁,h₂];exact rate_nonneg L
    · simp only [trunc,if_pos h₁,if_neg h₂,noise, dot_zero_right,zero_sub,abs_neg]
      exact tail_noise i j l k L x y (Or.inr (by omega))
    · simp only [trunc,if_neg h₁,if_pos h₂,noise,dot_zero_left,zero_sub,abs_neg]
      exact tail_noise i j l k L x y (Or.inl (by omega))
    · simp only [trunc,if_neg h₁,if_neg h₂,noise,dot_zero_right,zero_sub,abs_neg]
      exact tail_noise i j l k L x y (Or.inl (by omega))
lemma p_trunc_error (s t:State) (L:ℕ) :
  |p (s.1,trunc L s.2) (t.1,trunc L t.2)-p s t|≤(3/64:ℝ)*rate L := by
  rcases s with ⟨i,s⟩;rcases t with ⟨j,t⟩
  rw [density_expand,density_expand,root_truncU,root_truncV]
  rw [show 1-dot (rootVec i) (rootVec j)+dot (rootVec i) (noise V j t)-dot (rootVec j) (noise U i s)+dot (noise U i (trunc L s)) (noise V j (trunc L t)) -
    (1-dot (rootVec i) (rootVec j)+dot (rootVec i) (noise V j t)-dot (rootVec j) (noise U i s)+dot (noise U i s) (noise V j t)) =
    dot (noise U i (trunc L s)) (noise V j (trunc L t))-dot (noise U i s) (noise V j t) by ring]
  exact noise_trunc i j s t L

def pActual (e:Data↪ℕ) (a b:Space e) : ℝ := p ((realizeEquiv e).symm a) ((realizeEquiv e).symm b)
lemma rate_lim : Tendsto rate atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).comp (Nat.tendsto_div_const_atTop (by decide : (3:ℕ)≠0))
lemma p_cont (e:Data↪ℕ) : Continuous (fun z:Space e×Space e=>pActual e z.1 z.2) := by
  let opt (L:ℕ) (z:Space e×Space e) := p (truncState L ((realizeEquiv e).symm z.1)) (truncState L ((realizeEquiv e).symm z.2))
  have Hu : TendstoUniformly opt (fun z:Space e×Space e=>pActual e z.1 z.2) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have H : Tendsto (fun L:ℕ=>(3/64:ℝ)*rate L) atTop (𝓝 0) := by simpa using rate_lim.const_mul (3/64:ℝ)
    filter_upwards [H.eventually_lt_const hε] with L hL z
    rw [dist_comm,Real.dist_eq]
    exact (p_trunc_error ((realizeEquiv e).symm z.1) ((realizeEquiv e).symm z.2) L).trans_lt hL
  exact Hu.continuous (Eventually.of_forall (fun L=>trunc_pair_cont e L p)).frequently
end
end CompactChain
