import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

structure DLaw (α : Type*) where
  mass : α→ℝ≥0∞
  total : ∑' x,mass x=1

instance {α : Type*} : CoeFun (DLaw α) (fun _ => α→ℝ≥0∞) := ⟨DLaw.mass⟩

theorem DLaw.le_one {α : Type*} (p : DLaw α) (x : α) : p x≤1 := by
  rw [← p.total]; exact ENNReal.le_tsum x

theorem DLaw.ne_top {α : Type*} (p : DLaw α) (x : α) : p x≠⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (p.le_one x)

def DLaw.prob {α : Type*} (p : DLaw α) (A : Set α) : ℝ≥0∞ := by
  classical
  exact ∑' x,if x∈A then p x else 0

theorem prob_univ {α : Type*} (p : DLaw α) : p.prob univ=1 := by simp [DLaw.prob,p.total]
theorem prob_empty {α : Type*} (p : DLaw α) : p.prob ∅=0 := by simp [DLaw.prob]

theorem prob_le {α : Type*} (p : DLaw α) {A B : Set α} (h : A⊆B) : p.prob A≤p.prob B := by
  classical
  unfold DLaw.prob
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x∈A
  · simp [hx,h hx]
  · simp [hx]

theorem prob_le_one {α : Type*} (p : DLaw α) (A : Set α) : p.prob A≤1 := by
  rw [← prob_univ p]; exact prob_le p (subset_univ _)

theorem prob_ne_top {α : Type*} (p : DLaw α) (A : Set α) : p.prob A≠⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p A)

theorem prob_compl {α : Type*} (p : DLaw α) (A : Set α) : p.prob A+p.prob Aᶜ=1 := by
  classical
  unfold DLaw.prob
  rw [← ENNReal.tsum_add]
  simpa only [Set.mem_compl_iff] using (show (∑' x,((if x∈A then p x else 0)+(if x∉A then p x else 0)))=1 by
    convert p.total using 1
    congr 1; funext x; by_cases h : x∈A <;> simp [h])

theorem prob_union {α : Type*} (p : DLaw α) (A B : Set α) : p.prob (A∪B)≤p.prob A+p.prob B := by
  classical
  unfold DLaw.prob
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp [ha,hb]

theorem prob_fin_union {α : Type*} (p : DLaw α) {ι : Type*} (s : Finset ι) (A : ι→Set α) :
    p.prob (⋃ i∈s,A i)≤∑ i∈s,p.prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have H : (⋃ j∈insert i s,A j)=A i ∪ (⋃ j∈s,A j) := by ext x; simp [or_comm,or_left_comm,or_assoc]
    rw [H]
    exact (prob_union p _ _).trans (add_le_add_right ih _)

def push {α β : Type*} (p : DLaw α) (f : α→β) : DLaw β := by
  classical
  refine ⟨fun y => ∑' x, if f x=y then p x else 0,?_⟩
  rw [ENNReal.tsum_comm]
  have E (x : α) : (∑' y : β, if f x=y then p x else 0)=p x := by
    rw [tsum_eq_single (f x)]
    · simp
    · intro y hy; simp [Ne.symm hy]
  simp_rw [E]; exact p.total

theorem push_prob {α β : Type*} (p : DLaw α) (f : α→β) (A : Set β) :
    (push p f).prob A = p.prob (f ⁻¹' A) := by
  classical
  change (∑' y,if y∈A then (∑' x,if f x=y then p x else 0) else 0) = _
  have E (y : β) : (if y∈A then (∑' x,if f x=y then p x else 0) else 0)=
      ∑' x,if y∈A ∧ f x=y then p x else 0 := by
    by_cases h : y∈A <;> simp [h]
  simp_rw [E]
  rw [ENNReal.tsum_comm]
  unfold DLaw.prob
  congr 1
  funext x
  by_cases hx : f x∈A
  · have H (y:β) : (y∈A ∧ f x=y) ↔ f x=y := ⟨And.right,fun h => ⟨h ▸ hx,h⟩⟩
    simp only [H]
    rw [tsum_eq_single (f x)]
    · simp [hx]
    · intro y hy; simp [Ne.symm hy]
  · have H (y:β) : ¬(y∈A ∧ f x=y) := fun h => hx (h.2.symm ▸ h.1)
    simp [H,hx]

def cond {α : Type*} (p : DLaw α) (A : Set α) (hA : p.prob A≠0) : DLaw α := by
  classical
  refine ⟨fun x => if x∈A then p x/(p.prob A) else 0,?_⟩
  have E (x : α) : (if x∈A then p x/(p.prob A) else 0)=(if x∈A then p x else 0)/(p.prob A) := by split_ifs <;> simp
  simp_rw [E,div_eq_mul_inv,ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel hA (prob_ne_top p A)

theorem cond_prob {α : Type*} (p : DLaw α) (A B : Set α) (hA : p.prob A≠0) :
    (cond p A hA).prob B = p.prob (A∩B)/(p.prob A) := by
  classical
  change (∑' x,if x∈B then (if x∈A then p x/(p.prob A) else 0) else 0)=_
  have E (x:α) : (if x∈B then (if x∈A then p x/(p.prob A) else 0) else 0)=
      (if x∈A∩B then p x else 0)/(p.prob A) := by by_cases ha:x∈A <;> by_cases hb:x∈B <;> simp [ha,hb]
  simp_rw [E,div_eq_mul_inv,ENNReal.tsum_mul_right]
  congr 1
  unfold DLaw.prob
  apply tsum_congr
  intro x
  by_cases hx : x∈A∩B <;> simp [hx]

def iidMass {α : Type*} (p : DLaw α) {n : ℕ} (x : Fin n→α) : ℝ≥0∞ :=
  ∏ i : Fin n,p (x i)

theorem iidMass_cons {α : Type*} (p : DLaw α) (n : ℕ) (x : α) (y : Fin n→α) :
    iidMass p (Fin.cons x y)=p x*iidMass p y := by simp [iidMass,Fin.prod_univ_succ]

theorem iidMass_total {α : Type*} (p : DLaw α) (n : ℕ) : ∑' x : Fin n→α,iidMass p x=1 := by
  induction n with
  | zero => simp [iidMass]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq (iidMass p),ENNReal.tsum_prod']
    change (∑' x : α,∑' y : Fin n→α,iidMass p (Fin.cons x y))=1
    simp_rw [iidMass_cons,ENNReal.tsum_mul_left,ih,mul_one]
    exact p.total

def iid {α : Type*} (p : DLaw α) (n : ℕ) : DLaw (Fin n→α) := ⟨iidMass p,iidMass_total p n⟩

theorem iid_coord {α : Type*} (p : DLaw α) (n : ℕ) (i : Fin n) (A : Set α) :
    (iid p n).prob {x | x i∈A}=p.prob A := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold DLaw.prob
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n+1) => α) i).tsum_eq,ENNReal.tsum_prod']
    have E (a : α) (b : Fin n→α) :
        (if (@Fin.insertNth n (fun _ => α) i a b) i∈A then iidMass p (@Fin.insertNth n (fun _ => α) i a b) else 0)=
        (if a∈A then p a else 0)*iidMass p b := by
      have H : iidMass p (@Fin.insertNth n (fun _ => α) i a b)=p a*iidMass p b := by
        unfold iidMass
        rw [Fin.prod_univ_succAbove _ i]
        simp
      simp only [Fin.insertNth_apply_same,H]
      split_ifs <;> simp
    change (∑' a : α,∑' b : Fin n→α,if (@Fin.insertNth n (fun _ => α) i a b) i∈A then iidMass p (@Fin.insertNth n (fun _ => α) i a b) else 0)=_
    simp_rw [E,ENNReal.tsum_mul_left,iidMass_total,mul_one]

theorem iid_union {α : Type*} (p : DLaw α) (n : ℕ) (A : Set α) :
    (iid p n).prob {x | ∃ i : Fin n,x i∈A}≤(n:ℝ≥0∞)*p.prob A := by
  have H : {x : Fin n→α | ∃ i,x i∈A}=(⋃ i∈(univ : Finset (Fin n)),{x | x i∈A}) := by ext x; simp
  rw [H]
  apply le_trans (prob_fin_union _ _ _)
  simp [iid_coord,nsmul_eq_mul]

def TVClose {α : Type*} (p q : DLaw α) (ε : ℝ≥0∞) : Prop :=
  ∀ A : Set α,p.prob A≤q.prob A+ε ∧ q.prob A≤p.prob A+ε

theorem tv_symm {α : Type*} {p q : DLaw α} {ε : ℝ≥0∞} (h : TVClose p q ε) : TVClose q p ε :=
  fun A => (h A).symm

theorem tv_trans {α : Type*} {p q r : DLaw α} {ε δ : ℝ≥0∞} (h : TVClose p q ε) (h' : TVClose q r δ) :
    TVClose p r (ε+δ) := by
  intro A
  constructor
  · calc
      _ ≤ _ := (h A).1
      _ ≤ (r.prob A+δ)+ε := add_le_add_left (h' A).1 _
      _ = _ := by ac_rfl
  · calc
      _ ≤ _ := (h' A).2
      _ ≤ (p.prob A+ε)+δ := add_le_add_left (h A).2 _
      _ = _ := by ac_rfl

theorem tv_push {α β : Type*} {p q : DLaw α} {ε : ℝ≥0∞} (h : TVClose p q ε) (f : α→β) :
    TVClose (push p f) (push q f) ε := by
  intro A; simp_rw [push_prob]; exact h _

theorem tv_if_agree {α β : Type*} (p : DLaw α) (f g : α→β) (A : Set α)
    (h : ∀ x∈A,f x=g x) : TVClose (push p f) (push p g) (p.prob Aᶜ) := by
  intro B
  simp_rw [push_prob]
  constructor
  · apply le_trans (prob_le p (B:=g ⁻¹' B∪Aᶜ) ?_) (prob_union p _ _)
    intro x hx
    by_cases ha : x∈A
    · apply Or.inl
      change g x∈B
      change f x∈B at hx
      simpa [←h x ha] using hx
    · exact Or.inr ha
  · apply le_trans (prob_le p (B:=f ⁻¹' B∪Aᶜ) ?_) (prob_union p _ _)
    intro x hx
    by_cases ha : x∈A
    · apply Or.inl
      change f x∈B
      change g x∈B at hx
      simpa [h x ha] using hx
    · exact Or.inr ha
end
end Janson

