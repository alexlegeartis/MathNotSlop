import FourCones
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem pad_factor {Δ : ℝ} (hΔ : 0≤Δ) (hD : Δ≤1/4) :
    1≤(1-Δ/2)⁻¹ ∧ (1-Δ/2)⁻¹-1≤Δ := by
  have hp : 0<1-Δ/2 := by linarith only [hD]
  rw [inv_eq_one_div]
  constructor
  · exact (le_div_iff₀ hp).2 (by nlinarith only [hΔ])
  · have H : 1/(1-Δ/2)≤1+Δ := (div_le_iff₀ hp).2 (by
      nlinarith only [mul_nonneg hΔ (show 0≤1-Δ by linarith only [hD])])
    linarith only [H]

theorem padded_ear {Δ q A B : ℝ} (hΔ : 0≤Δ) (hD : Δ≤1/4)
    (hq : Δ*(1-Δ/2)≤q) (hA : (1-Δ/2)⁻¹≤A) (hB : 1≤B) :
    Δ≤A*B*q := by
  have hp : 0<1-Δ/2 := by linarith only [hD]
  have hi := (pad_factor hΔ hD).1
  have ha : 0≤A := by linarith only [hA,hi]
  have hq0 : 0≤q := le_trans (mul_nonneg hΔ hp.le) hq
  calc
    Δ = (1-Δ/2)⁻¹ * (Δ*(1-Δ/2)) := by rw [← mul_assoc, mul_comm (1-Δ/2)⁻¹ Δ, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
    _ ≤ A*q := mul_le_mul hA hq (mul_nonneg hΔ hp.le) ha
    _ ≤ A*B*q := by
      apply mul_le_mul_of_nonneg_right _ hq0
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hB)]

theorem padding_cost {ι : Type*} [Fintype ι] (blocks : Finset ι)
    {Δ : ℝ} (hΔ : 0≤Δ) (hD : Δ≤1/4) (hK : blocks.card≤4) :
    ∃ l : ι→ℝ, (∀ i,1≤l i) ∧
      (∀ i∈blocks,(1-Δ/2)⁻¹≤l i) ∧ ∑ i,(l i-1)≤4*Δ := by
  classical
  have hp := pad_factor hΔ hD
  let l : ι→ℝ := fun i => if i∈blocks then (1-Δ/2)⁻¹ else 1
  refine ⟨l,fun i=>by dsimp [l]; split_ifs <;> linarith only [hp.1], ?_,?_⟩
  · intro i hi
    simp [l,hi]
  · have E (i : ι) : l i - 1 = if i∈blocks then (1-Δ/2)⁻¹-1 else 0 := by
      dsimp [l]
      split_ifs <;> simp
    simp_rw [E]
    rw [← Finset.sum_filter]
    have eq : Finset.filter (fun i=>i∈blocks) Finset.univ = blocks := by
      ext i
      simp
    rw [eq,Finset.sum_const,nsmul_eq_mul]
    have H : (blocks.card:ℝ)≤4 := by exact_mod_cast hK
    calc
      _ ≤ (blocks.card:ℝ)*Δ := mul_le_mul_of_nonneg_left hp.2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right H hΔ

theorem close_edge_list {ι : Type*} [Fintype ι] (u : ι→ℝ × ℝ) (l : ι→ℝ)
    (corners : Fin 4→ι) {Δ:ℝ} (hΔ : Δ≤1/4)
    (hu : ∀ j,unitBox (u j)) (hn : ∀i,move (u (corners i)) (corner i)≤Δ) :
    ∃ l' : ι→ℝ, (∀ j,l j≤l' j) ∧
      (∑ j,l' j*(u j).1)=0 ∧ (∑ j,l' j*(u j).2)=0 ∧
      ∑ j,(l' j-l j)≤4*(|∑ j,l j*(u j).1|+|∑ j,l j*(u j).2|) := by
  classical
  let z : ℝ × ℝ := (-(∑ j,l j*(u j).1),-(∑ j,l j*(u j).2))
  obtain ⟨i,a,b,ha,hb,hcost,he⟩ := sampled_cones_cover (fun i=>u (corners i)) Δ hΔ (fun _=>hu _) hn z
  let l' : ι→ℝ := fun j => l j+(if j=corners i then a else 0)+(if j=corners (i+1) then b else 0)
  have E (g : ι→ℝ) : ∑ j,l' j*g j = (∑ j,l j*g j)+a*g (corners i)+b*g (corners (i+1)) := by
    dsimp [l']
    simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  refine ⟨l',?_,?_,?_,?_⟩
  · intro j
    dsimp [l']
    split_ifs <;> linarith only [ha,hb]
  · rw [E]
    have J := congrArg Prod.fst he
    dsimp [z] at J
    linarith only [J]
  · rw [E]
    have J := congrArg Prod.snd he
    dsimp [z] at J
    linarith only [J]
  · rw [Finset.sum_sub_distrib]
    have E' := E (fun _=>1)
    simp only [mul_one] at E'
    rw [E']
    dsimp [z] at hcost
    simp only [abs_neg] at hcost
    linarith only [hcost]

#print axioms padding_cost
#print axioms padded_ear
#print axioms close_edge_list
end OSP.HeilbronnRounding
