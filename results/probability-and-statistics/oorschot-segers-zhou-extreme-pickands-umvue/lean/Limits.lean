import Estimators

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Real Set Filter Finset
open scoped BigOperators Topology ENNReal
namespace Pickands

def topGap (a b c:ℝ):ℝ:=high a b c-mid a b c
lemma topGap_swap12 (a b c:ℝ):topGap a b c=topGap b a c:=by
  simp [topGap,high,mid,low,max_left_comm,min_left_comm,add_comm]
lemma topGap_swap23 (a b c:ℝ):topGap a b c=topGap a c b:=by
  simp [topGap,high,mid,low,max_comm,min_comm,add_right_comm]

def VLim (n:ℕ) (x:Sample n):ℝ:=pairSum n (fun i j=>|x j-x i|)/(n.choose 2:ℝ)
def ULim (n:ℕ) (x:Sample n):ℝ:=tripleSum n (fun i j k=>topGap (x i) (x j) (x k))/(n.choose 3:ℝ)

def rankPair (n:ℕ) (x:Sample n):ℝ:=pairSum n (fun i j=>x j-x i)/(n.choose 2:ℝ)
def rankTriple (n:ℕ) (x:Sample n):ℝ:=tripleSum n (fun _ j k=>x k-x j)/(n.choose 3:ℝ)

lemma rankPair_meas (n:ℕ):Measurable (rankPair n):=by
  apply Measurable.div _ measurable_const
  exact pairSum_meas _ (fun i j=>(measurable_pi_apply j).sub (measurable_pi_apply i))
lemma rankTriple_meas (n:ℕ):Measurable (rankTriple n):=by
  apply Measurable.div _ measurable_const
  exact tripleSum_meas _ (fun _ j k=>(measurable_pi_apply k).sub (measurable_pi_apply j))
lemma VLim_meas (n:ℕ):Measurable (VLim n):=by
  apply Measurable.div _ measurable_const
  apply pairSum_meas (n:=n)
  intro i j; fun_prop
lemma ULim_meas (n:ℕ):Measurable (ULim n):=by
  apply Measurable.div _ measurable_const
  apply tripleSum_meas
  intro i j k
  simp only [topGap,high,mid,low]
  fun_prop

lemma VLim_rank {n:ℕ} (x:Sample n) (hx:Monotone x):VLim n x=rankPair n x:=by
  unfold VLim rankPair
  congr 1
  unfold pairSum
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  by_cases h:i<j
  · simp [h,abs_of_nonneg (sub_nonneg.mpr (hx h.le))]
  · simp [h]

lemma ULim_rank {n:ℕ} (x:Sample n) (hx:Monotone x):ULim n x=rankTriple n x:=by
  unfold ULim rankTriple
  congr 1
  unfold tripleSum
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  by_cases h:i<j ∧ j<k
  · simp [h,topGap,high_ord (hx h.1.le) (hx h.2.le),mid_ord (hx h.1.le) (hx h.2.le)]
  · simp [h]

lemma VLim_perm {n:ℕ} (x:Sample n) (e:Equiv.Perm (Fin n)):VLim n (x∘e)=VLim n x:=by
  unfold VLim
  congr 1
  exact pairSum_perm (fun i j=>|x j-x i|) (fun i j=>abs_sub_comm _ _) e
lemma ULim_perm {n:ℕ} (x:Sample n) (e:Equiv.Perm (Fin n)):ULim n (x∘e)=ULim n x:=by
  unfold ULim
  congr 1
  exact tripleSum_perm (fun i j k=>topGap (x i) (x j) (x k))
    (fun i j k=>topGap_swap12 _ _ _) (fun i j k=>topGap_swap23 _ _ _) e

lemma normCumulative_meas (n:ℕ):Measurable (@normCumulative n):=by
  apply measurable_pi_lambda
  intro i
  unfold normCumulative cumulative
  apply measurable_finsum
  intro r hr
  by_cases h : r ≤ i
  · simpa [h] using (show Measurable (fun x:Sample n=>x r / den r) by fun_prop)
  · simp [h]

/-- Actual pair-gap limit has the exact independent-spacing variance,
using the already-checked permutation and coefficient identities. -/
theorem VLim_exact (E:KnownExp) {n:ℕ} (hn:3≤n):
    L2 (expSample n) (VLim n) ∧ variance (expSample n) (VLim n)=
      2*(2*(n:ℝ)-1)/(3*(n:ℝ)*((n:ℝ)-1)):=by
  obtain ⟨ord,hm,hs,hp,hlaw⟩:=E.order_law n
  let μ:=expSample n
  have he : VLim n = rankPair n∘ord:=by
    funext x
    obtain ⟨e,he⟩:=hp x
    calc
      _ = VLim n (ord x):=by rw [he,VLim_perm]
      _ = _:=VLim_rank (ord x) (hs x)
  have hW : rankPair n∘(@normCumulative n) = (fun x:Sample n=>∑ i:Fin n,pairWeight i*x i):=by
    funext x
    exact pair_normalized_weights x
  have hL2 : L2 μ (rankPair n∘(@normCumulative n)):=by
    rw [hW]
    exact (E.weighted_variance n pairWeight).1
  have hmL := (L2.map_iff (normCumulative_meas n) (rankPair_meas n) rfl).mp hL2
  constructor
  · rw [he]
    exact (L2.map_iff hm (rankPair_meas n) hlaw).mpr hmL
  · rw [he,variance_map hm (rankPair_meas n) hlaw,
      ←variance_map (normCumulative_meas n) (rankPair_meas n) rfl,hW,
      (E.weighted_variance n pairWeight).2,pair_variance_formula hn]

theorem ULim_exact (E:KnownExp) {n:ℕ} (hn:3≤n):
    L2 (expSample n) (ULim n) ∧ variance (expSample n) (ULim n)=
      3*(3*(n:ℝ)^2-6*(n:ℝ)+1)/(5*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)):=by
  obtain ⟨ord,hm,hs,hp,hlaw⟩:=E.order_law n
  let μ:=expSample n
  have he : ULim n = rankTriple n∘ord:=by
    funext x
    obtain ⟨e,he⟩:=hp x
    calc
      _ = ULim n (ord x):=by rw [he,ULim_perm]
      _ = _:=ULim_rank (ord x) (hs x)
  have hW : rankTriple n∘(@normCumulative n) = (fun x:Sample n=>∑ i:Fin n,tripleWeight i*x i):=by
    funext x
    exact triple_normalized_weights x
  have hL2 : L2 μ (rankTriple n∘(@normCumulative n)):=by
    rw [hW]
    exact (E.weighted_variance n tripleWeight).1
  have hmL := (L2.map_iff (normCumulative_meas n) (rankTriple_meas n) rfl).mp hL2
  constructor
  · rw [he]
    exact (L2.map_iff hm (rankTriple_meas n) hlaw).mpr hmL
  · rw [he,variance_map hm (rankTriple_meas n) hlaw,
      ←variance_map (normCumulative_meas n) (rankTriple_meas n) rfl,hW,
      (E.weighted_variance n tripleWeight).2,triple_variance_formula hn]

#print axioms VLim_exact
#print axioms ULim_exact
end Pickands
