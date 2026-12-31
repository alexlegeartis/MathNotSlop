import Contact
import Scale
namespace Void.Scale
noncomputable section
variable {m : ℕ} (a : Scale m)
def A (i : Fin m) : P := (0,0,a.z i)
def B (j : Fin m) : P := (0,4-4*a.u j,-2+a.u j)
def C (k : Fin m) : P := (2*a.s k+a.s k/8,100-2*a.s k^2-2*a.s k*(a.s k/8),-a.D)
def witness (i j k : Fin m) : P := pt (a.s k) (a.u j) 0 (a.z i)
lemma hits (i j k : Fin m) :
    a.witness i j k - a.A i ∈ K ∧ a.witness i j k - a.B j ∈ K ∧ a.witness i j k - a.C k ∈ K := by
  obtain ⟨hl,hu⟩ := a.ub j k
  obtain ⟨hz,hi⟩ := a.zb i
  have hs := a.sp k
  have h := a.sb k
  have d := a.Dl
  have e := a.Dbound k
  have f : a.s k^4*(a.s k/8-a.u j)/8 ≥ a.D := by
    linarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hs.le 4)]
  refine ⟨?_,?_,?_⟩
  · rw [show a.witness i j k - a.A i = pt (a.s k) (a.u j) 0 0 by ext <;> simp [witness,A,pt]]
    exact member (a.idx k) hl (by change a.u j ≤ a.s k/8; linarith) le_rfl (by norm_num)
      le_rfl (by have := rp (a.idx k); simp; positivity) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
  · rw [show a.witness i j k - a.B j = pt (a.s k) (a.u j) (4-4*a.u j) (2-a.u j+a.z i)
        by ext <;> simp [witness,B,pt] <;> ring]
    apply member (a.idx k) hl
    · change a.u j ≤ a.s k/8; linarith
    · linarith
    · linarith
    · linarith
    · have hp := mul_nonneg (pow_nonneg (rp (a.idx k)).le 4) hl; linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  · rw [show a.witness i j k - a.C k = flip (pt (a.s k) (a.s k/8-a.u j) 0 (-a.D-a.z i))
        by ext <;> simp [witness,C,pt,flip] <;> ring]
    apply Void.symm
    apply member (a.idx k)
    · linarith
    · change a.s k/8-a.u j ≤ a.s k/8; linarith
    · norm_num
    · norm_num
    · linarith
    · change _ ≤ 0 + a.s k^4*(a.s k/8-a.u j)/8; linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
lemma ac {i k : Fin m} {p : P} (ha : p - a.A i ∈ K) (hc : p - a.C k ∈ K) :
    gap (a.s k) p = 0 ∧ -a.D ≤ p.2.2 ∧ p.2.2 ≤ a.z i ∧
    a.z i - p.2.2 ≤ a.s k^4*(p.1-a.s k)/8 ∧
    a.s k ≤ p.1 ∧ p.1 ≤ a.s k+a.s k/8 := by
  have b : face (a.s k) (p-a.A i) := ha.2.1 (a.idx k)
  have c : face (a.s k) (flip (p-a.C k)) := hc.2.2 (a.idx k)
  simp only [face,gap,A,C,flip,Prod.fst_sub,Prod.snd_sub] at b c
  have t := pow_pos (a.sp k) 4
  unfold gap
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · by_contra! h
    linarith [mul_neg_of_pos_of_neg t (sub_neg.mpr h)]
  · by_contra! h
    linarith [mul_neg_of_pos_of_neg t (sub_neg.mpr h)]
lemma close {i j k : Fin m} {p : P} (ha : p - a.A i ∈ K) (hb : p - a.B j ∈ K)
    (hc : p - a.C k ∈ K) : |p.1-a.s k-a.u j| < a.δ/2 := by
  obtain ⟨hg,hl,hu,_⟩ := a.ac ha hc
  have h : face (a.s k) (p-a.B j) := hb.2.1 (a.idx k)
  simp only [face,gap,B,Prod.fst_sub,Prod.snd_sub] at h
  have h0 := (a.zb i).2
  have t := a.sb k
  have e := a.sp k
  have q : 33*a.D < a.s k*a.δ/2 := by
    unfold D
    linarith [mul_le_mul_of_nonneg_right (a.sl k) a.δ0.le, mul_pos e a.δ0]
  have g := mul_le_mul_of_nonneg_left hl e.le
  have w := mul_le_mul_of_nonneg_right t a.D0.le
  have b := mul_nonpos_of_nonneg_of_nonpos e.le (hu.trans h0)
  unfold gap at hg
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ e.le <;> linarith
lemma unique {i j k i' j' k' : Fin m} {p : P}
    (ha : p - a.A i ∈ K) (hb : p - a.B j ∈ K) (hc : p - a.C k ∈ K)
    (ha' : p - a.A i' ∈ K) (hb' : p - a.B j' ∈ K) (hc' : p - a.C k' ∈ K) :
    i=i' ∧ j=j' ∧ k=k' := by
  obtain ⟨_,_,u,v,l,rh⟩ := a.ac ha hc
  obtain ⟨_,_,u',v',_,_⟩ := a.ac ha' hc
  obtain ⟨_,_,_,_,l',rh'⟩ := a.ac ha hc'
  have e := abs_lt.mp (a.close ha hb hc)
  have f := abs_lt.mp (a.close ha hb' hc)
  have t := a.thin k (v := p.1-a.s k) (by
    have d : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    have g := mul_le_mul_of_nonneg_right d a.δ0.le
    unfold Scale.u at e; linarith [a.δ0])
  refine ⟨?_,?_,?_⟩
  · rcases lt_trichotomy i i' with h|h|h
    · linarith [a.zSep h]
    · exact h
    · linarith [a.zSep h]
  · rcases lt_trichotomy j j' with h|h|h
    · linarith [a.uSep h]
    · exact h
    · linarith [a.uSep h]
  · rcases lt_trichotomy k k' with h|h|h
    · have h' : 2*a.s k' ≤ a.s k := sep (Nat.add_lt_add_left h a.n)
      linarith [a.sp k']
    · exact h
    · have h' : 2*a.s k ≤ a.s k' := sep (Nat.add_lt_add_left h a.n)
      linarith [a.sp k]
