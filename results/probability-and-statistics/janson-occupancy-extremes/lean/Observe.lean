import Top
import Count
import TV
import IidTV
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def obs (h k : ℕ) : ℕ := if h<k then k+1 else 0
def upperSet (h : ℕ) : Set ℕ := {k|h<k}
def tailSet (b : ℕ) : Set ℕ := {k|b<k}

/-- Source Eq.(18.46) is this two-sided additive version, retaining
    zero masses and the independent tail errors separately. -/
def RelativeClose (p q : DLaw ℕ) (b : ℕ) (d : ℝ≥0∞) : Prop :=
  ∀ k≤b,p k≤q k+d*p k ∧ q k≤p k+d*p k

theorem relative_event (p q : DLaw ℕ) (H A : Set ℕ) (sub : A⊆H) (b : ℕ) (d : ℝ≥0∞)
    (h : RelativeClose p q b d) :
    p.prob A≤q.prob A+d*p.prob H+p.prob (tailSet b) ∧
    q.prob A≤p.prob A+d*p.prob H+q.prob (tailSet b) := by
  classical
  unfold DLaw.prob
  rw [← ENNReal.tsum_mul_left]
  simp only [← ENNReal.tsum_add]
  constructor <;> apply ENNReal.tsum_le_tsum <;> intro k <;> by_cases ha:k∈A
  · have hh := sub ha
    by_cases hk:k≤b
    · simpa [ha,hh,tailSet,not_lt_of_ge hk] using (h k hk).1
    · simp [ha,hh,tailSet,lt_of_not_ge hk]
  · simp [ha]
  · have hh := sub ha
    by_cases hk:k≤b
    · simpa [ha,hh,tailSet,not_lt_of_ge hk] using (h k hk).2
    · simp [ha,hh,tailSet,lt_of_not_ge hk]
  · simp [ha]

theorem observe_tv (p q : DLaw ℕ) (h b : ℕ) (d : ℝ≥0∞) (H : RelativeClose p q b d) :
    TVClose (push p (obs h)) (push q (obs h)) (d*p.prob (upperSet h)+p.prob (tailSet b)+q.prob (tailSet b)) := by
  classical
  let P := push p (obs h)
  let Q := push q (obs h)
  let e := d*p.prob (upperSet h)+p.prob (tailSet b)+q.prob (tailSet b)
  have nozero (A : Set ℕ) (ha : 0∉A) : P.prob A≤Q.prob A+e ∧ Q.prob A≤P.prob A+e := by
    unfold P Q
    rw [push_prob,push_prob]
    have inc : obs h ⁻¹' A⊆upperSet h := by
      intro k hk
      by_cases hkh:h<k
      · exact hkh
      · exfalso; apply ha; simpa [obs,hkh] using hk
    have H' := relative_event p q (upperSet h) (obs h ⁻¹' A) inc b d H
    constructor
    · calc
        _ ≤ _ := H'.1
        _ ≤ _ := by unfold e; rw [← add_assoc,← add_assoc]; exact le_self_add
    · calc
        _ ≤ _ := H'.2
        _ ≤ p.prob (obs h ⁻¹' A)+d*p.prob (upperSet h)+q.prob (tailSet b)+p.prob (tailSet b) := le_self_add
        _ = _ := by unfold e; ac_rfl
  intro A
  change P.prob A≤Q.prob A+e ∧ Q.prob A≤P.prob A+e
  by_cases ha:0∈A
  · have H' := nozero Aᶜ (by simpa using ha)
    constructor
    · apply (ENNReal.add_le_add_iff_left (prob_ne_top Q Aᶜ)).mp
      calc
        _ ≤ (P.prob Aᶜ+e)+P.prob A := add_le_add_left H'.2 _
        _ = _ := by rw [show P.prob Aᶜ+e+P.prob A=P.prob A+P.prob Aᶜ+e by ac_rfl,prob_compl P A,← prob_compl Q A]; ac_rfl
    · apply (ENNReal.add_le_add_iff_left (prob_ne_top P Aᶜ)).mp
      calc
        _ ≤ (Q.prob Aᶜ+e)+Q.prob A := add_le_add_left H'.1 _
        _ = _ := by rw [show Q.prob Aᶜ+e+Q.prob A=Q.prob A+Q.prob Aᶜ+e by ac_rfl,prob_compl Q A,← prob_compl P A]; ac_rfl
  · exact nozero A ha

def geCount {n : ℕ} (h : ℕ) (x : Fin n→ℕ) : ℕ := (univ.filter (fun i=>h≤x i)).card

theorem top_obs {n j h : ℕ} (x : Fin n→ℕ) (hc : j≤geCount h x) :
    topVector x j=topVector (reconstruct h (fun i=>obs h (x i))) j := by
  classical
  funext i
  have E (l : Fin n) : reconstruct h (fun i=>obs h (x i)) l=max h (x l) := by
    unfold reconstruct obs
    by_cases hh:h<x l
    · simp [hh,max_eq_right hh.le]
    · simp [hh,max_eq_left (le_of_not_gt hh)]
  have H (k : ℕ) : countGT x k < i.val+1 ↔ countGT (reconstruct h (fun i=>obs h (x i))) k < i.val+1 := by
    by_cases hk:h≤k
    · have E' : univ.filter (fun l : Fin n => k<x l)=univ.filter (fun l : Fin n=>k<reconstruct h (fun i=>obs h (x i)) l) := by
        ext l; simp only [mem_filter,Finset.mem_univ,true_and,E,max_lt_iff] -- LT of max
        simp [not_lt_of_ge hk]
      simp only [countGT,E']
    · have hlt : k<h := lt_of_not_ge hk
      have H1 : geCount h x≤countGT x k := by
        apply Finset.card_le_card
        intro l hl
        exact mem_filter.mpr ⟨Finset.mem_univ _,hlt.trans_le (mem_filter.mp hl).2⟩
      have H2 : geCount h x≤countGT (reconstruct h (fun i=>obs h (x i))) k := by
        apply Finset.card_le_card
        intro l hl
        apply mem_filter.mpr
        exact ⟨Finset.mem_univ _,by rw [E]; exact hlt.trans_le (le_max_left _ _)⟩
      have h1 : ¬(countGT x k < i.val+1) := by omega
      have h2 : ¬(countGT (reconstruct h (fun i=>obs h (x i))) k < i.val+1) := by omega
      simp [h1,h2]
  unfold topVector orderStat
  apply le_antisymm
  · exact Nat.find_min' (countGT_small x i.val) ((H _).mpr (Nat.find_spec (countGT_small (reconstruct h (fun i=>obs h (x i))) i.val)))
  · exact Nat.find_min' (countGT_small (reconstruct h (fun i=>obs h (x i))) i.val) ((H _).mp (Nat.find_spec (countGT_small x i.val)))

def pointZero : DLaw ℕ := by
  refine ⟨fun k=>if k=0 then 1 else 0,?_⟩
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

def geObs (h k : ℕ) : ℕ := if h≤k then 1 else 0

theorem geObs_law (p : DLaw ℕ) (h : ℕ) :
    push p (geObs h)=recLaw (p.prob {k | h≤k}) (prob_le_one _ _) pointZero := by
  classical
  apply DLaw.ext; intro z
  cases z with
  | zero =>
    have H : (push p (geObs h)) 0=p.prob {k|¬h≤k} := by
      rw [← prob_single _ 0,push_prob]
      congr 1; ext k; simp [geObs]
    rw [H]
    have E := prob_compl p {k|h≤k}
    change p.prob {k | h≤k}+p.prob {k|¬h≤k}=1 at E
    change p.prob {k|¬h≤k}=1-p.prob {k|h≤k}
    exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by simpa [add_comm] using E)
  | succ z =>
    by_cases hz:z=0
    · subst z
      rw [← prob_single _ 1,push_prob]
      change p.prob ((geObs h) ⁻¹' {1})=p.prob {k|h≤k}*pointZero 0
      have E : (geObs h) ⁻¹' ({1}:Set ℕ)={k|h≤k} := by ext k; simp [geObs]
      rw [E]
      simp [pointZero]
    · change (push p (geObs h)) (z+1)=p.prob {k|h≤k}*pointZero z
      rw [← prob_single _ (z+1),push_prob]
      have E : (geObs h) ⁻¹' ({z+1}:Set ℕ)=∅ := by ext k; simp [geObs,hz]; by_cases H:h≤k <;> simp [H,hz]
      rw [E,prob_empty]
      simp [pointZero,hz]

theorem geCount_eq (n h : ℕ) (x : Fin n→ℕ) :
    revealedCount (fun i=>geObs h (x i))=geCount h x := by
  rw [revealedCount_card]
  unfold geCount
  congr 1
  ext i; simp [geObs]

theorem geCount_low (p : DLaw ℕ) (h n j : ℕ) (ha: p.prob {k|h≤k}<1) :
    ((iid p n).prob {x|geCount h x<j}).toReal≤(2:ℝ)^j/(1+(n:ℝ)*(p.prob {k|h≤k}).toReal/2) := by
  have H := count_low_bound (p.prob {k|h≤k}) ha pointZero n j
  have E := iid_push p (geObs h) n
  rw [geObs_law] at E
  have H' := push_prob (iid p n) (fun x i=>geObs h (x i)) {z|revealedCount z<j}
  rw [E] at H'
  rw [H'] at H
  simpa [Set.preimage,geCount_eq] using H

end
end Janson

