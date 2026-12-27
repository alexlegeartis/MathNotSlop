import Wythoff.Tracks
import Wythoff.Mex

namespace Wythoff
noncomputable section

/-- The four biased residual equations let the finite checker lift an
actual pair of input prefixes through one more digit. -/
def Witness (n e : Nat) : Prop :=
  ∃ x y, Run x y (state e) ∧
  width (Q x) + lx e = 2 ∧ width (Q y) + ly e = 2 ∧
  x + 16 = S n + rx e ∧ S x + 16 = Z n + sx e ∧
  y + 16 = Z n + ry e ∧ S y + 16 = 2*S n + n + sy e

theorem Witness.step {n e f b : Nat} (h : Witness n e) (hb : b < width (Q n))
    (hc : forwardTest e f b = true) : Witness (S n+b) f := by
  obtain ⟨x,y,hr,hx,hy,h1,h2,h3,h4⟩ := h
  simp only [forwardTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hu : lx f < width (Q x) := by omega
  have hv : ly f < width (Q y) := by omega
  refine ⟨S x+lx f,S y+ly f,?_,?_,?_,?_⟩
  · rw [hc.2]; exact hr.step hu hv
  · rw [(child x _ hu).2]; exact (step_ok (q_lt _) hu).2.2
  · rw [(child y _ hv).2]; exact (step_ok (q_lt _) hv).2.2
  · unfold Z at *
    rw [(child x _ hu).1,(child y _ hv).1,(child n _ hb).1]
    omega

def Holds (n i : Nat) :=
  i < plans ∧ label i = Q n ∧ ∀ k, k < lengthP i → Witness n (item i k)

private theorem boot : Holds 0 0 := by
  refine ⟨by decide, Q_zero.symm, fun k hk => ?_⟩
  have h0 : 0 < width (Q 0) := (row_ok (q_lt 0)).1
  have h1 : 1 < width (Q 0) := by rw [Q_zero]; decide
  have h2 : 0 < width (Q 1) := (row_ok (q_lt 1)).1
  have z := S_zero
  have u : S 1 = 2 := S_small (by decide : 1 ≤ 11)
  have v : S 2 = 3 := S_small (by decide : 2 ≤ 11)
  have r01 := Run.root.step h0 h1
  have r10 := Run.root.step h1 h0
  have r11 := Run.root.step h1 h1
  rw [z] at r01 r10 r11
  change Run 0 1 1 at r01
  have r02 := r01.step h0 h2
  have r12 := r01.step h1 h2
  rw [z,u] at r02 r12
  change Run 0 2 4 at r02
  have r13 := r02.step h1 (row_ok (q_lt 2)).1
  rw [z,v] at r13
  change k < 7 at hk
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | refine ⟨0,1,r01,?_⟩
    | refine ⟨0,0,Run.root,?_⟩
    | refine ⟨0,2,r02,?_⟩
    | refine ⟨1,0,r10,?_⟩
    | refine ⟨1,1,r11,?_⟩
    | refine ⟨1,2,r12,?_⟩
    | refine ⟨1,3,r13,?_⟩
  all_goals
    unfold Z
    simp [Q_small (by decide : 0 < 11), Q_small (by decide : 1 < 11),
      Q_small (by decide : 2 < 11), Q_small (by decide : 3 < 11),
      z,u,v,S_small (by decide : 3 ≤ 11)]
    all_goals decide

theorem Holds.extend {i n b : Nat} (h : Holds n i) (hb : b < width (Q n)) :
    Holds (S n+b) (nextP i b) := by
  obtain ⟨hi,hq,hw⟩ := h
  have hc := checked plans_ok hi
  simp only [planTest, Bool.and_eq_true] at hc
  have ht := checked hc.2 (i := b) (by rw [hq]; exact hb)
  simp only [branchTest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  refine ⟨ht.1.1, ?_, fun k hk => ?_⟩
  · rw [ht.1.2,hq,(child n _ hb).2]
  · have he := checked ht.2 hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact (hw _ he.1).step hb he.2

theorem Path.plan_exists {n s q : Nat} (h : Path n s q) : ∃ i, Holds n i := by
  induction h with
  | root => exact ⟨0,boot⟩
  | step h hb ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨rfl,rfl⟩ := (path _).unique h
    exact ⟨_,hi.extend hb⟩

theorem accept_pair (n : Nat) : Accept (a true n) (b true n) := by
  obtain ⟨i,hi,hq,hw⟩ := (path n).plan_exists
  have hc := checked plans_ok hi
  simp only [planTest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hl,hf⟩,hx⟩,hy⟩,_⟩ := hc
  rw [hq] at hx hy
  obtain ⟨x,y,hr,_,_,h1,_,h2,_⟩ := hw 0 hl
  have ha : a true n + 2 = S n + (plusA (Q n) + 1 - eps (Q n)) := a_eq true n
  have hd : d true n + 4 = n + plusD (Q n) := d_eq true n
  unfold Z at h2
  have ex : a true n = x := by omega
  have ey : b true n = y := by unfold b; omega
  rw [ex,ey]
  exact ⟨_,hr,hf⟩

theorem Pair.accept {x y} (h : Pair true x y) : Accept x y := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact accept_pair i
  · exact (accept_pair i).swap

theorem accept_iff (x y : Nat) : Accept x y ↔ Pair true x y := by
  refine ⟨fun h => ?_, Pair.accept⟩
  obtain ⟨i,hi,_⟩ := coordinate true x
  have hv : ∃ z, Pair true x z := by
    rcases hi with hx|hx
    · exact ⟨_,i,.inl ⟨hx.symm,rfl⟩⟩
    · exact ⟨_,i,.inr ⟨hx.symm,rfl⟩⟩
  obtain ⟨z,hz⟩ := hv
  obtain ⟨p,r,hp⟩ := h
  obtain ⟨q,s,hq⟩ := hz.accept
  rw [r.functional s hp hq]
  exact hz

end
end Wythoff
