import Base
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
open scoped BigOperators
namespace SP
noncomputable section

lemma blockcol_le (v : V) (hv : positive v) (i : ℕ) : blockcol v i ≤ v.2 := by
  apply Nat.ceil_le.mpr
  have ha : 0 < (v.1:ℝ) := by exact_mod_cast hv.1
  apply (div_le_iff₀ ha).2
  nlinarith [show 0 ≤ (v.2:ℝ)*(i:ℝ) by positivity]
lemma blockcol_pos (v : V) (hv : positive v) {i : ℕ} (hi : i < v.1) : 1 ≤ blockcol v i := by
  apply Nat.one_le_ceil_iff.mpr
  have ha : 0 < (v.1:ℝ) := by exact_mod_cast hv.1
  have hb : 0 < (v.2:ℝ) := by exact_mod_cast hv.2
  have hi' : (i:ℝ) < v.1 := by exact_mod_cast hi
  positivity
lemma blockcol_zero (v : V) (hv : positive v) : blockcol v 0=v.2 := by
  unfold blockcol
  have ha : (v.1:ℝ) ≠ 0 := by exact_mod_cast hv.1.ne'
  rw [Nat.cast_zero,sub_zero,mul_div_cancel_right₀ _ ha,Nat.ceil_natCast]
lemma block_le (v : V) (hv : positive v) : block v ≤ v.1*v.2 := by
  unfold block
  calc
    _ ≤ ∑ i ∈ Finset.range v.1,v.2 := Finset.sum_le_sum (fun i _=>blockcol_le v hv i)
    _ = _ := by simp
lemma width_le_block (v : V) (hv : positive v) : v.1 ≤ block v := by
  unfold block
  calc
    _ = ∑ _i ∈ Finset.range v.1,1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i hi=>blockcol_pos v hv (Finset.mem_range.mp hi))
lemma height_le_block (v : V) (hv : positive v) : v.2 ≤ block v := by
  unfold block
  rw [← blockcol_zero v hv]
  exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hv.1)
lemma block_pair (v : V) (hv : positive v) {i : ℕ} (hi : i < v.1) :
    v.2 ≤ blockcol v i+blockcol v (v.1-1-i) := by
  let j := v.1-1-i
  have hsum : i+j+1=v.1 := by dsimp [j]; omega
  have hs : (i:ℝ)+(j:ℝ)+1=(v.1:ℝ) := by exact_mod_cast hsum
  have ha : 0 < (v.1:ℝ) := by exact_mod_cast hv.1
  have hb : 0 ≤ (v.2:ℝ) := by positivity
  have h1 := Nat.le_ceil ((v.2:ℝ)*((v.1:ℝ)-(i:ℝ))/(v.1:ℝ))
  have h2 := Nat.le_ceil ((v.2:ℝ)*((v.1:ℝ)-(j:ℝ))/(v.1:ℝ))
  change (v.2:ℝ)*((v.1:ℝ)-(i:ℝ))/(v.1:ℝ) ≤ (blockcol v i:ℝ) at h1
  change (v.2:ℝ)*((v.1:ℝ)-(j:ℝ))/(v.1:ℝ) ≤ (blockcol v j:ℝ) at h2
  have h3 : (v.2:ℝ) ≤ (v.2:ℝ)*((v.1:ℝ)-(i:ℝ))/(v.1:ℝ)+(v.2:ℝ)*((v.1:ℝ)-(j:ℝ))/(v.1:ℝ) := by
    rw [← add_div]
    apply (le_div_iff₀ ha).2
    nlinarith [congrArg (fun z:ℝ=>z*(v.2:ℝ)) hs]
  exact_mod_cast h3.trans (add_le_add h1 h2)
lemma twice_block (v : V) (hv : positive v) : v.1*v.2 ≤ 2*block v := by
  unfold block
  calc
    v.1*v.2 = ∑ _i ∈ Finset.range v.1,v.2 := by simp
    _ ≤ ∑ i ∈ Finset.range v.1,(blockcol v i+blockcol v (v.1-1-i)) :=
      Finset.sum_le_sum (fun i hi=>block_pair v hv (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_range_reflect,two_mul]
lemma sumA_le_mass {S : Finset V} (h : Valid S) : sumA S ≤ mass S := by
  unfold sumA mass
  exact (Finset.sum_le_sum fun v hv=>width_le_block v (h.1 v hv)).trans (Nat.le_add_right _ _)
lemma sumB_le_mass {S : Finset V} (h : Valid S) : sumB S ≤ mass S := by
  unfold sumB mass
  exact (Finset.sum_le_sum fun v hv=>height_le_block v (h.1 v hv)).trans (Nat.le_add_right _ _)
lemma coords_le_mass {S : Finset V} (h : Valid S) {v : V} (hv : v ∈ S) :
    v.1 ≤ mass S ∧ v.2 ≤ mass S := by
  exact ⟨(Finset.single_le_sum (fun _ _=>Nat.zero_le _) hv : v.1 ≤ sumA S).trans (sumA_le_mass h),
    (Finset.single_le_sum (fun _ _=>Nat.zero_le _) hv : v.2 ≤ sumB S).trans (sumB_le_mass h)⟩

lemma pair_min {S : Finset V} (h : Valid S) {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    min (v.1*w.2) (w.1*v.2) =
      (if v=w then v.1*v.2 else 0)+(if before v w then v.1*w.2 else 0)+
        (if before w v then w.1*v.2 else 0) := by
  by_cases he : v=w
  · subst w; simp [before]
  · rcases h.2 v hv w hw he with hlt|hlt
    · have hnot := before_asymm hlt
      simp [he,hlt,hnot,min_eq_left (show v.1*w.2 ≤ w.1*v.2 from hlt.le)]
    · have hnot := before_asymm hlt
      simp [he,hlt,hnot,min_eq_right (show w.1*v.2 ≤ v.1*w.2 from hlt.le)]
lemma cost2_eq {S : Finset V} (h : Valid S) :
    cost2 S=(∑ v ∈ S,v.1*v.2)+2*cross S := by
  unfold cost2 cross
  calc
    _ = ∑ v ∈ S,∑ w ∈ S,((if v=w then v.1*v.2 else 0)+(if before v w then v.1*w.2 else 0)+
        (if before w v then w.1*v.2 else 0)) := by
      exact Finset.sum_congr rfl fun v hv=>Finset.sum_congr rfl fun w hw=>pair_min h hv hw
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      have hdiag : (∑ v ∈ S,∑ w ∈ S,if v=w then v.1*v.2 else 0)=∑ v ∈ S,v.1*v.2 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_eq_single v]
        · simp
        · intro w hw hne; simp [Ne.symm hne]
        · intro h; exact (h hv).elim
      have hswap : (∑ v ∈ S,∑ w ∈ S,if before w v then w.1*v.2 else 0)=
          ∑ v ∈ S,∑ w ∈ S,if before v w then v.1*w.2 else 0 := Finset.sum_comm
      rw [hdiag,hswap,two_mul,add_assoc]
lemma cost2_le {S : Finset V} (h : Valid S) : cost2 S ≤ 2*mass S := by
  rw [cost2_eq h,mass,mul_add]
  apply Nat.add_le_add_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv=>twice_block v (h.1 v hv)

lemma pref_add_le {S : Finset V} {v : V} (hv : v ∈ S) : pref S v+v.1 ≤ sumA S := by
  classical
  let T := S.filter (fun w=>before w v)
  have hn : v ∉ T := by intro ht; exact before_irrefl v (Finset.mem_filter.mp ht).2
  have hs : insert v T ⊆ S := Finset.insert_subset_iff.mpr ⟨hv,Finset.filter_subset _ _⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs (fun (w:V) _ _=>Nat.zero_le w.1)
  rw [Finset.sum_insert hn] at h
  simpa [pref,T,sumA,add_comm] using h
lemma column_zero {S : Finset V} {i : ℕ} (hi : sumA S ≤ i) : column S i=0 := by
  unfold column
  apply Finset.sum_eq_zero
  intro v hv
  have h := (pref_add_le hv).trans hi
  rw [if_neg (fun H=>Nat.not_lt_of_ge h H.2)]
lemma sum_column_one {S : Finset V} {v : V} (hv : v ∈ S) :
    (∑ i ∈ Finset.range (sumA S),if (pref S v ≤ i ∧ i < pref S v+v.1)
      then tailB S v+blockcol v (i-pref S v) else 0) = v.1*tailB S v+block v := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range (sumA S)).filter (fun i=>pref S v ≤ i ∧ i < pref S v+v.1)=
      Finset.Ico (pref S v) (pref S v+v.1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    have h := pref_add_le hv
    omega
  rw [hset,Finset.sum_Ico_eq_sum_range]
  simp [block,Finset.sum_add_distrib]
lemma sum_column (S : Finset V) :
    (∑ i ∈ Finset.range (sumA S),column S i)=mass S := by
  unfold column mass
  rw [Finset.sum_comm]
  calc
    _ = ∑ v ∈ S,(v.1*tailB S v+block v) :=
      Finset.sum_congr rfl fun v hv=>sum_column_one hv
    _ = _ := by
      rw [Finset.sum_add_distrib,add_comm]
      congr 1
      unfold cross tailB
      exact Finset.sum_congr rfl fun v hv=>by rw [Finset.mul_sum,Finset.sum_filter] <;> simp [mul_ite]
lemma size_encoding (c : ChainPrior) (S : {S:Finset V // Valid S}) : size (c.e S)=mass S.val := by
  unfold size
  have hs : (c.e S).val.support ⊆ Finset.range (sumA S.val) := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (by rw [c.shape, column_zero (Nat.le_of_not_gt hn)])
  rw [Finset.sum_subset hs (fun i _ hi=>Finsupp.notMem_support_iff.mp hi)]
  simp_rw [c.shape]
  exact sum_column S.val
end
end SP
