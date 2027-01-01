import Blocks
import Filler
open Set Filter Topology
namespace Dales
noncomputable section
open scoped Classical
variable {Γ B : Type*} [AddCommGroup Γ] [Infinite Γ] [Countable Γ]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
variable (D : Data Γ B)
def ClosePair (η : ℝ) (a b : B) : Prop :=
  ∀ γ, ∃ x y : ℝ, 0<x ∧ x≤y ∧ y≤(1+η)*x ∧ D.ev b γ=(x:ℂ) ∧ D.ev a γ=(y:ℂ)
theorem construct_pair (W : Windows D) {η : ℝ} (hη : 0<η) {u : B}
    (huN : ¬IsUnit u)
    (hu : ∀ γ, ∃ t : ℝ, 1≤t ∧ t≤1+η ∧ D.ev u γ=(t:ℂ))
    (hclosed : ∀ C : ℝ, 0≤C → IsClosed (coeffBall D C)) :
    ∃ a b : B, a∈D.A ∧ b∈D.A ∧ ClosePair D η a b ∧ ∀ k : ℕ, ∀ h : B, b^(k+1)≠a*h := by
  have hune (γ : Γ) : D.ev u γ≠0 := by
    obtain ⟨t,ht,ht',he⟩ := hu γ
    rw [he]; exact_mod_cast (show t≠0 by linarith)
  obtain ⟨N,hN⟩ := choose_blocks D W hclosed huN hune
  obtain ⟨c,hc⟩ := shifts (fun j => W.support (N j))
  let Q : Blocks D W := ⟨N,c,hc⟩
  obtain ⟨r,hr,hr0,hrpos⟩ := filler D (unionBlocks Q)
  let a := aZero Q u+r
  let b := bZero Q+r
  have ha : a∈D.A := D.A.add_mem (aZero_mem Q u) hr
  have hb : b∈D.A := D.A.add_mem (bZero_mem Q) hr
  have hon (j : ℕ) (γ : Γ) (h : onBlock Q j γ) :
      D.ev b γ=(epsilon j:ℂ)*D.ev (W.w (N j)) (γ-c j) ∧
      D.ev a γ=(epsilon j:ℂ)*(D.ev (W.w (N j)) (γ-c j)*D.ev u (γ-c j)) := by
    constructor
    · unfold b; rw [ev_add,bZero_on Q j γ h,hr0 γ ⟨j,h⟩,add_zero,bTerm_ev]
    · unfold a; rw [ev_add,aZero_on Q u j γ h,hr0 γ ⟨j,h⟩,add_zero,aTerm_ev]
  refine ⟨a,b,ha,hb,?_,?_⟩
  · intro γ
    by_cases h : γ∈unionBlocks Q
    · obtain ⟨j,hj⟩ := h
      obtain ⟨x,hx,hxe⟩ := W.nonneg (N j) (γ-c j)
      obtain ⟨t,ht,ht',hte⟩ := hu (γ-c j)
      have hxp : 0<x := by
        have hne := (W.exact_support (N j) (γ-c j)).mp hj
        rw [hxe] at hne
        have h0 : x≠0 := by intro hh; apply hne; simp [hh]
        exact lt_of_le_of_ne hx (Ne.symm h0)
      have ⟨he1,he2⟩ := hon j γ hj
      have hε := eps_pos j
      refine ⟨epsilon j*x,epsilon j*x*t,by positivity,?_,?_,?_,?_⟩
      · nlinarith [mul_nonneg (show 0≤epsilon j*x by positivity) (show 0≤t-1 by linarith)]
      · nlinarith [mul_nonneg (show 0≤epsilon j*x by positivity) (show 0≤1+η-t by linarith)]
      · rw [he1,hxe,Complex.ofReal_mul]
      · rw [he2,hxe,hte,Complex.ofReal_mul,Complex.ofReal_mul]; ring
    · obtain ⟨t,ht,he⟩ := hrpos γ h
      refine ⟨t,t,ht,le_rfl,by nlinarith [mul_pos hη ht],?_,?_⟩
      · unfold b; rw [ev_add,bZero_off Q γ h,zero_add,he]
      · unfold a; rw [ev_add,aZero_off Q u γ h,zero_add,he]
  · intro k h he
    obtain ⟨j0,hj0⟩ := exists_nat_gt ‖h‖
    let j := max k j0
    have hjk : k≤j := le_max_left _ _
    have hj : ‖h‖ < (j:ℝ)+1 := by
      have hh : (j0:ℝ)≤j := by exact_mod_cast (le_max_right k j0)
      linarith
    have hident : bump Q j * h = ((epsilon j:ℂ)^k) • D.shift (c j) (quotientBlock D W u (N j) k) := by
      apply D.inj
      funext γ
      rw [ev_mul,bump_ev,ev_smul,D.shift_ev,block_eval]
      change D.ev (W.w (N j)) (γ-c j)*D.ev h γ =
        (epsilon j:ℂ)^k*(D.ev (W.w (N j)) (γ-c j)^(k+1)/D.ev u (γ-c j))
      by_cases hg : onBlock Q j γ
      · have hh := congrFun (congrArg D.ev he) γ
        have ⟨he1,he2⟩ := hon j γ hg
        simp only [ev_pow,ev_mul,he1,he2] at hh
        have hε : (epsilon j:ℂ)≠0 := by exact_mod_cast (eps_pos j).ne'
        rw [← mul_div_assoc]
        apply (eq_div_iff (hune _)).2
        apply mul_left_cancel₀ hε
        calc
          _ = ((epsilon j:ℂ)*(D.ev (W.w (N j)) (γ-c j)*D.ev u (γ-c j)))*D.ev h γ := by ring
          _ = ((epsilon j:ℂ)*D.ev (W.w (N j)) (γ-c j))^(k+1) := hh.symm
          _ = _ := by rw [mul_pow,pow_succ' (epsilon j:ℂ) k]; ring
      · have H : D.ev (W.w (N j)) (γ-c j)=0 := block_off Q j γ hg
        simp [H]
    have hn1 : ‖bump Q j*h‖≤‖h‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by rw [bump,D.shift_norm]; exact W.unit_norm _))
    rw [hident,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_pos j),D.shift_norm] at hn1
    have H := hN j k hjk
    linarith
end
end Dales
