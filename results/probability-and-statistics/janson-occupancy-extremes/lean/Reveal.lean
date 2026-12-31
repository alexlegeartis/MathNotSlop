import Record
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def tailGT (p : DLaw ℕ) (h : ℕ) : ℝ≥0∞ := p.prob {k | h<k}

theorem prob_finset {α : Type*} (p : DLaw α) (S : Finset α) : p.prob (S : Set α)=∑ x∈S,p x := by
  classical
  unfold DLaw.prob
  rw [tsum_eq_sum (s:=S)]
  · apply sum_congr rfl; intro x hx; simp [hx]
  · intro x hx; simp [hx]

theorem tail_small (p : DLaw ℕ) (a : ℝ≥0∞) (ha : 0<a) (h1 : a<1) : ∃ h : ℕ,tailGT p h≤a := by
  classical
  have H : 1-a < ∑' k : ℕ,p k := by
    change 1-a < ∑' k : ℕ,p.mass k
    rw [p.total]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha.ne'
  rw [ENNReal.tsum_eq_iSup_sum] at H
  obtain ⟨S,hS⟩ := lt_iSup_iff.mp H
  let h := ∑ x∈S,x
  have hincl : {k : ℕ | h<k}⊆(S : Set ℕ)ᶜ := by
    intro k hk hk'
    have hle : k≤h := by
      exact single_le_sum (f:=id) (fun j _ => Nat.zero_le _) hk'
    exact (not_le_of_gt hk) hle
  have hc := prob_compl p (S : Set ℕ)
  rw [prob_finset] at hc
  have Hreal : ((∑ x∈S,p x:ℝ≥0∞)).toReal+(p.prob (S : Set ℕ)ᶜ).toReal=1 := by
    have H := congrArg ENNReal.toReal hc
    rw [ENNReal.toReal_add (by rw [← prob_finset]; exact prob_ne_top _ _) (prob_ne_top _ _),ENNReal.toReal_one] at H
    exact H
  have hS' := (ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top) (by rw [← prob_finset]; exact prob_ne_top _ _)).mpr hS
  rw [ENNReal.toReal_sub_of_le h1.le ENNReal.one_ne_top,ENNReal.toReal_one] at hS'
  have Hc : p.prob (S : Set ℕ)ᶜ≤a := by
    apply (ENNReal.toReal_le_toReal (prob_ne_top _ _) (ne_top_of_lt h1)).mp
    linarith
  exact ⟨h,(prob_le p hincl).trans Hc⟩

theorem tailGE_split (p : DLaw ℕ) (h : ℕ) :
    p.prob {k | h≤k}=p h+tailGT p h := by
  classical
  unfold tailGT DLaw.prob
  -- expand singleton term before splitting into equal and strictly greater
  have E : p h=∑' k : ℕ,if k=h then p k else 0 := by
    symm; rw [tsum_eq_single h]
    · simp
    · intro k hk; simp [hk]
  rw [E,← ENNReal.tsum_add]
  apply tsum_congr; intro k
  rcases lt_trichotomy k h with hlt|heq|hgt
  · simp [Set.mem_setOf_eq,not_le_of_gt hlt,not_lt_of_ge hlt.le,hlt.ne]
  · subst k; simp
  · simp [Set.mem_setOf_eq,hgt,hgt.le,hgt.ne']

theorem quantile (p : DLaw ℕ) (a : ℝ≥0∞) (ha : 0<a) (h1 : a<1) :
    ∃ h : ℕ,tailGT p h≤a ∧ a≤p h+tailGT p h := by
  classical
  have E := tail_small p a ha h1
  let h := Nat.find E
  refine ⟨h,Nat.find_spec E,?_⟩
  rw [← tailGE_split]
  cases hh : h with
  | zero =>
    have H : {k : ℕ | 0≤k}=univ := by ext k; simp
    rw [H,prob_univ]; exact h1.le
  | succ v =>
    have H : ¬ tailGT p v≤a := Nat.find_min E (show v<Nat.find E by change v<h; omega)
    have S : {k : ℕ | v+1≤k}={k | v<k} := by ext k; simp
    rw [S]
    exact le_of_lt (lt_of_not_ge H)

def revealSub (p : DLaw ℕ) (a : ℝ≥0∞) (h k : ℕ) : ℝ≥0∞ :=
  (if h<k then p k else 0)+(if k=h then a-tailGT p h else 0)

theorem revealSub_le (p : DLaw ℕ) (a : ℝ≥0∞) (h : ℕ) (hupper : a≤p h+tailGT p h) (k : ℕ) :
    revealSub p a h k≤p k := by
  unfold revealSub
  rcases lt_trichotomy k h with hlt|heq|hgt
  · simp [not_lt_of_ge hlt.le,ne_of_lt hlt]
  · subst k
    simp only [lt_irrefl,if_false,if_true,zero_add]
    exact tsub_le_iff_right.mpr (by simpa [add_comm] using hupper)
  · simp [hgt,hgt.ne']

theorem revealSub_total (p : DLaw ℕ) (a : ℝ≥0∞) (h : ℕ) (hlower : tailGT p h≤a) :
    (∑' k,revealSub p a h k)=a := by
  unfold revealSub
  rw [ENNReal.tsum_add]
  have E : (∑' k : ℕ,if h<k then p k else 0)=tailGT p h := by
    unfold tailGT DLaw.prob
    apply tsum_congr; intro k; by_cases hk:h<k <;> simp [hk]
  rw [E,tsum_eq_single h]
  · simp only [if_true]
    exact add_tsub_cancel_of_le hlower
  · intro k hk; simp [hk]

theorem revealRemainder_total (p : DLaw ℕ) (a : ℝ≥0∞) (h : ℕ) (ha : a<1)
    (hlower : tailGT p h≤a) (hupper : a≤p h+tailGT p h) :
    (∑' k,(p k-revealSub p a h k))=1-a := by
  have E (k : ℕ) : revealSub p a h k+(p k-revealSub p a h k)=p k :=
    add_tsub_cancel_of_le (revealSub_le p a h hupper k)
  have H : a+(∑' k,(p k-revealSub p a h k))=1 := by
    calc
      _ = (∑' k,revealSub p a h k)+(∑' k,(p k-revealSub p a h k)) := by rw [revealSub_total p a h hlower]
      _ = 1 := by rw [← ENNReal.tsum_add]; simp_rw [E]; exact p.total
  exact (ENNReal.add_right_inj (ne_top_of_lt ha)).mp (H.trans (add_tsub_cancel_of_le ha.le).symm)

def quantileHigh (p : DLaw ℕ) (a : ℝ≥0∞) (h : ℕ) (ha0 : 0<a) (ha1 : a<1)
    (hlower : tailGT p h≤a) : DLaw ℕ := by
  refine ⟨fun k=>revealSub p a h k/a,?_⟩
  simp_rw [div_eq_mul_inv,ENNReal.tsum_mul_right]
  rw [revealSub_total p a h hlower]
  exact ENNReal.mul_inv_cancel ha0.ne' (ne_top_of_lt ha1)

def quantileLow (p : DLaw ℕ) (a : ℝ≥0∞) (h : ℕ) (ha0 : 0<a) (ha1 : a<1)
    (hlower : tailGT p h≤a) (hupper : a≤p h+tailGT p h) : DLaw ℕ := by
  refine ⟨fun k=>(p k-revealSub p a h k)/(1-a),?_⟩
  simp_rw [div_eq_mul_inv,ENNReal.tsum_mul_right]
  rw [revealRemainder_total p a h ha1 hlower hupper]
  exact ENNReal.mul_inv_cancel (tsub_pos_of_lt ha1).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)

theorem reveal_exists (p : DLaw ℕ) (a : ℝ≥0∞) (ha : 0<a) (h1 : a<1) : Nonempty (Revelation p a) := by
  obtain ⟨h,hl,hu⟩ := quantile p a ha h1
  refine ⟨⟨quantileLow p a h ha h1 hl hu,quantileHigh p a h ha h1 hl,h,ha,h1,?_,?_,?_⟩⟩
  · intro k
    change p k=(1-a)*((p k-revealSub p a h k)/(1-a))+a*(revealSub p a h k/a)
    rw [ENNReal.mul_div_cancel (tsub_pos_of_lt h1).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top),
      ENNReal.mul_div_cancel ha.ne' (ne_top_of_lt h1)]
    exact (tsub_add_cancel_of_le (revealSub_le p a h hu k)).symm
  · intro k hk
    change (p k-revealSub p a h k)/(1-a)=0
    simp [revealSub,hk,hk.ne',tsub_self]
  · intro k hk
    change revealSub p a h k/a=0
    simp [revealSub,not_lt_of_ge hk.le,hk.ne]

end
end Janson

