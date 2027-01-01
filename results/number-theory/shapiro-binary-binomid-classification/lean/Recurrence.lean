import Periodic

namespace SB
open Finset
open scoped BigOperators

lemma rec_pos {P Q:ℤ} {F:Seq} (rec:Rec P Q F) : Rec P Q (pos F) := by
  intro n
  exact rec (n+1)

lemma geo_from_three {P Q:ℤ} {f:Seq} (r:Rec P Q f) {C:ℤ}
    (h1:f 1=C*f 0) (h2:f 2=C*f 1) : Geometric f := by
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero=>exact h1
  | one=>exact h2
  | more n hprev hnext=>
    calc
      f (n+2+1)=P*f (n+2)-Q*f (n+1) := r (n+1)
      _=P*(C*f (n+1))-Q*(C*f n) := congrArg₂ (fun x y=>P*x-Q*y) hnext hprev
      _=C*(P*f (n+1)-Q*f n) := by ring
      _=C*f (n+2) := by rw [r n]

def Hankel (F:Seq) : ℤ := F 0*F 2-F 1^2

lemma hankel_step {P Q:ℤ} {F:Seq} (r:Rec P Q F) :
    F 1*F 3-F 2^2=Q*Hankel F := by
  have H := r 0
  have H' := r 1
  norm_num at H H'
  rw [H',H]
  unfold Hankel
  rw [H]
  ring

lemma geometric_of_hankel_zero {P Q:ℤ} {F:Seq} (r:Rec P Q F)
    (hf:Nonzero (pos F)) (bin:Binomid (pos F)) (H:Hankel F=0) :
    Geometric (pos F) := by
  have hdvd : F 1∣F 2 := by simpa [pos] using bin 1 1
  obtain ⟨C,hC⟩:=hdvd
  have hs := hankel_step r
  rw [H,mul_zero] at hs
  have h12 : F 1*F 3=F 2^2 := sub_eq_zero.mp hs
  have h23 : F 3=C*F 2 := by
    apply mul_left_cancel₀ (hf 0)
    calc
      F 1*F 3=F 2^2 := h12
      _=F 1*(C*F 2) := by rw [hC]; ring
  exact geo_from_three (rec_pos r) (by change F 2=C*F 1; rw [hC,mul_comm]) h23

/-- Literal zero-based positive-index recurrence when Q=0. The source's
    printed n≥1 leaves its first two terms arbitrary, hence the additional
    single divisibility test. -/
theorem qzero_binomid {P:ℤ} {f:Seq} (r:Rec P 0 f) : Binomid f ↔ f 0∣f 1 := by
  constructor
  · intro h; simpa using h 1 1
  · intro h
    apply chain_binomid
    apply chain_of_succ
    intro n
    cases n with
    | zero=>exact h
    | succ k=>
      have H:=r k
      simp only [zero_mul,sub_zero] at H
      exact ⟨P,by rw [H,mul_comm]⟩
theorem qzero_alllevel {P:ℤ} {f:Seq} (r:Rec P 0 f) (hf:Nonzero f) :
    AllLevel f ↔ f 0∣f 1 := by
  constructor
  · intro h; exact (qzero_binomid r).mp h.1
  · intro h
    apply chain_alllevel hf
    apply chain_of_succ
    intro n
    cases n with
    | zero=>exact h
    | succ k=>
      have H:=r k
      simp only [zero_mul,sub_zero] at H
      exact ⟨P,by rw [H,mul_comm]⟩

lemma qzero_pos_geometric {P:ℤ} {F:Seq} (r:Rec P 0 F) :
    Geometric (pos F) := by
  refine ⟨P,?_⟩
  intro n
  have H:=r n
  simp at H
  exact H

/-- If the initial backward value is fractional in the literal original
    recurrence, multiplication by Q clears it without changing either
    binomid property. -/
def extend (P Q:ℤ) (f:Seq) : Seq
  | 0 => P*f 0-f 1
  | n+1 => Q*f n

lemma extend_rec {P Q:ℤ} {f:Seq} (r:Rec P Q f) : Rec P Q (extend P Q f) := by
  intro n
  cases n with
  | zero=>simp [extend]; ring
  | succ k=>
    change Q*f (k+2)=P*(Q*f (k+1))-Q*(Q*f k)
    rw [r k]
    ring
@[simp] lemma extend_pos (P Q:ℤ) (f:Seq) : pos (extend P Q f)=(fun n=>Q*f n) := rfl
@[simp] lemma extend_zero (P Q:ℤ) (f:Seq) : extend P Q f 0=P*f 0-f 1 := rfl

lemma geo_scale_iff (f:Seq) {C:ℤ} (hC:C≠0) :
    Geometric (fun n=>C*f n) ↔ Geometric f := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    intro n
    apply mul_left_cancel₀ hC
    calc
      C*f (n+1)=a*(C*f n) := h n
      _=C*(a*f n) := by ring
  · rintro ⟨a,h⟩
    exact ⟨a,fun n=>by simp [h n,mul_left_comm]⟩

lemma finite_block_scale_iff (f:Seq) (r:ℕ) {C:ℤ} (hC:C≠0) :
    FiniteBlock (fun n=>C*f n) r ↔ FiniteBlock f r := by
  unfold FiniteBlock
  simp_rw [block_scale,mul_dvd_mul_iff_left (pow_ne_zero _ hC)]
lemma finite_rect_scale_iff (f:Seq) (r:ℕ) {C:ℤ} (hC:C≠0) :
    FiniteRect (fun n=>C*f n) r ↔ FiniteRect f r := by
  unfold FiniteRect
  simp_rw [rectangle_scale,mul_dvd_mul_iff_left (pow_ne_zero _ (pow_ne_zero _ hC))]

/-- The four equivalent integer coefficient cases for distinct nonzero
    quadratic roots with root-of-unity ratio, from Ward p613 / Somer-Carlip
    Theorem 3.5. The common power C is explicit. -/
def TorsionCoeffs (P Q:ℤ) : Prop :=
  P=0 ∨ Q=P^2 ∨ P^2=2*Q ∨ P^2=3*Q
def TorsionCase (P Q:ℤ) (r:ℕ) (C:ℤ) : Prop :=
  Q≠0 ∧ ((r=2∧P=0∧C= -Q) ∨ (r=3∧Q=P^2∧C= -P^3) ∨
    (r=4∧P^2=2*Q∧C= -Q^2) ∨ (r=6∧P^2=3*Q∧C= -Q^3))

lemma torsion_case_exists {P Q:ℤ} (hQ:Q≠0) (h:TorsionCoeffs P Q) :
    ∃ r C,TorsionCase P Q r C := by
  rcases h with h|h|h|h
  · exact ⟨2,-Q,hQ,Or.inl ⟨rfl,h,rfl⟩⟩
  · exact ⟨3,-P^3,hQ,Or.inr (Or.inl ⟨rfl,h,rfl⟩)⟩
  · exact ⟨4,-Q^2,hQ,Or.inr (Or.inr (Or.inl ⟨rfl,h,rfl⟩))⟩
  · exact ⟨6,-Q^3,hQ,Or.inr (Or.inr (Or.inr ⟨rfl,h,rfl⟩))⟩
lemma torsion_r {P Q C:ℤ} {r:ℕ} (h:TorsionCase P Q r C) : 0<r ∧ r≤6 := by
  rcases h.2 with h|h|h|h <;> rw [h.1] <;> decide
lemma torsion_c_nonzero {P Q C:ℤ} {r:ℕ} (h:TorsionCase P Q r C) : C≠0 := by
  rcases h with ⟨hQ,h⟩
  rcases h with h|h|h|h
  · simp [h.2.2,hQ]
  · have hP:P≠0:=by intro he; apply hQ; simp [h.2.1,he]
    simp [h.2.2,hP]
  · simp [h.2.2,hQ]
  · simp [h.2.2,hQ]

lemma recurrence_three {P Q:ℤ} {f:Seq} (r:Rec P Q f) (n:ℕ) :
    f (n+3)=(P^2-Q)*f (n+1)-P*Q*f n := by
  have h:=r (n+1)
  change f (n+3)=P*f (n+2)-Q*f (n+1) at h
  rw [h,r n]
  ring
lemma recurrence_four {P Q:ℤ} {f:Seq} (r:Rec P Q f) (n:ℕ) :
    f (n+4)=(P^3-2*P*Q)*f (n+1)+(Q^2-P^2*Q)*f n := by
  have h:=r (n+2)
  change f (n+4)=P*f (n+3)-Q*f (n+2) at h
  rw [h,recurrence_three r n,r n]
  ring

/-- Full small-order drift identities computed directly from the recurrence. -/
theorem torsion_drift {P Q C:ℤ} {r:ℕ} {f:Seq} (R:Rec P Q f)
    (h:TorsionCase P Q r C) : Drift f r C := by
  rcases h with ⟨hQ,h⟩
  rcases h with ⟨hr,hp,hc⟩|⟨hr,hp,hc⟩|⟨hr,hp,hc⟩|⟨hr,hp,hc⟩
  · intro n
    rw [hr,hc,R n,hp]
    ring
  · intro n
    rw [hr,hc,recurrence_three R n,hp]
    ring
  · intro n
    have H:P^3=P*(2*Q) := by rw [←hp]; ring
    rw [hr,hc,recurrence_four R n,H,hp]
    ring
  · intro n
    have H:P^3=P*(3*Q) := by rw [←hp]; ring
    have h3 : f (n+3)=2*Q*f (n+1)-P*Q*f n := by rw [recurrence_three R n,hp]; ring
    have h4 : f (n+4)=P*Q*f (n+1)-2*Q^2*f n := by rw [recurrence_four R n,H,hp]; ring
    have h6:=recurrence_three R (n+3)
    change f (n+6)=(P^2-Q)*f (n+4)-P*Q*f (n+3) at h6
    rw [hr,hc,h6,h3,h4,hp]
    ring_nf
    rw [hp]
    ring

end SB
