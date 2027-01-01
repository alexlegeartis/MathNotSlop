import Kernel
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

/-- A finite probability vector (this is exactly a probability law on
all subsets of the finite state space). -/
def Prob {α:Type*} [Fintype α] (p:α→ℝ):Prop := (∀ x,0≤p x) ∧ (∑ x,p x)=1
lemma pi_prob {n:ℕ} {θ:ℝ} (hθ:0<θ):Prob (pi (n:=n) θ):=⟨pi_nonneg hθ,pi_sum n hθ⟩
lemma mass_nonneg {α:Type*} [Fintype α] {p:α→ℝ} (hp:Prob p) (A:Finset α):0≤eventMass p A:=
  sum_nonneg fun x _=>hp.1 x
lemma mass_le_one {α:Type*} [Fintype α] {p:α→ℝ} (hp:Prob p) (A:Finset α):eventMass p A≤1:=by
  unfold eventMass
  rw [←hp.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _=>hp.1 x)

def next {n:ℕ} (θ:ℝ) (p:Perm n→ℝ) (τ:Perm n):ℝ:=∑ σ:Perm n,p σ*kernel θ σ τ
lemma next_prob {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1) {p:Perm n→ℝ} (hp:Prob p):Prob (next θ p):=by
  refine ⟨fun τ=>sum_nonneg fun σ _=>mul_nonneg (hp.1 σ) (kernel_nonneg hθ h1 σ τ),?_⟩
  unfold next
  rw [sum_comm]
  simp_rw [←mul_sum,kernel_row_sum hn θ,mul_one]
  exact hp.2
lemma stationary_pi {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1):next θ (pi (n:=n) θ)=pi θ := by
  ext τ
  unfold next
  simp_rw [kernel_balance hθ h1 _ τ,←mul_sum,kernel_row_sum hn θ,mul_one]

lemma mass_next {n:ℕ} (θ:ℝ) (p:Perm n→ℝ) (A:Finset (Perm n)):
    eventMass (next θ p) A = ∑ σ:Perm n,p σ*eventMass (kernel θ σ) A := by
  unfold eventMass next
  rw [sum_comm]
  simp_rw [←mul_sum]
lemma row_prob {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ:Perm n):Prob (kernel θ σ):=
  ⟨kernel_nonneg hθ h1 σ,kernel_row_sum hn θ σ⟩

lemma prefix_next_bound {n m:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1)
    {p:Perm n→ℝ} (hp:Prob p):
    eventMass (next θ p) (prefixSet n m) ≥ eventMass p (prefixSet n m)-exitCoefficient θ m/(n:ℝ)^2 := by
  let A:=prefixSet n m
  let b:=exitCoefficient θ m/(n:ℝ)^2
  have hb:0≤b:=div_nonneg (exitCoefficient_nonneg hθ h1 m) (sq_nonneg _)
  have row (σ:Perm n) (hσ:σ∈A):1-b≤eventMass (kernel θ σ) A := by
    change 1-b≤eventMass (kernel θ σ) (prefixSet n m)
    rw [kernel_prefix_mass hn θ (mem_prefixSet.mp hσ)]
    exact sub_le_sub_left (exit_prob_bound hθ h1 (mem_prefixSet.mp hσ)) _
  have H : (eventMass p A)*(1-b) ≤ eventMass (next θ p) A := by
    rw [eventMass, sum_mul,mass_next]
    calc
      _ ≤ ∑ σ∈A,p σ*eventMass (kernel θ σ) A :=
        sum_le_sum fun σ hs=>mul_le_mul_of_nonneg_left (row σ hs) (hp.1 σ)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun σ _ _=>
        mul_nonneg (hp.1 σ) (mass_nonneg (row_prob hn hθ h1 σ) A))
  have H1:=mul_le_mul_of_nonneg_right (mass_le_one hp A) hb
  change eventMass p A-b≤eventMass (next θ p) A
  linarith only [H,H1]

def initial (n:ℕ) (σ:Perm n):ℝ := if σ=Equiv.refl (Fin n) then 1 else 0
def law (n:ℕ) (θ:ℝ):ℕ→Perm n→ℝ
  | 0=>initial n
  | t+1=>next θ (law n θ t)
lemma initial_prob (n:ℕ):Prob (initial n):=by
  refine ⟨fun σ=>by unfold initial; split_ifs <;> norm_num,?_⟩
  simp [initial]
lemma law_prob {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1) (t:ℕ):Prob (law n θ t):=by
  induction t with
  | zero=>exact initial_prob n
  | succ t ih=>exact next_prob hn hθ h1 ih
lemma initial_prefix (n m:ℕ):eventMass (initial n) (prefixSet n m)=1:=by
  simp [eventMass,initial,mem_prefixSet,id_fixed]
lemma law_prefix_survival {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:0<θ) (h1:θ<1) (m t:ℕ):
    1-(t:ℝ)*(exitCoefficient θ m/(n:ℝ)^2)≤eventMass (law n θ t) (prefixSet n m) := by
  induction t with
  | zero=>simp [law,initial_prefix]
  | succ t ih=>
    have H:=prefix_next_bound (m:=m) hn hθ h1 (law_prob hn hθ h1 t)
    change eventMass (law n θ t) _-exitCoefficient θ m/(n:ℝ)^2≤eventMass (law n θ (t+1)) _ at H
    push_cast
    linarith only [ih,H]

#print axioms next_prob
#print axioms stationary_pi
#print axioms prefix_next_bound
#print axioms law_prefix_survival
end
end Footrule
