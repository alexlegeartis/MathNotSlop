import GraphPD
import GeometryBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
open Finset
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def edgeW (v : I → V) (f : ℝ → ℝ) (i j : I) :=
  if i=j then 0 else f (dist (v i) (v j))
def VertexUniform (v : I → V) : Prop :=
  ∀ (f : ℝ → ℝ) (i j : I), ∑ a, edgeW v f i a = ∑ a, edgeW v f j a
lemma graph_uniform {A : Matrix I I ℝ} {k ε : ℝ} (v : I → V) (h : GraphData A k)
    (hD : ∀ i j, i ≠ j → dist (v i) (v j)^2 = 1+ε*A i j) : VertexUniform v := by
  intro f i j
  let u := f 1
  let b := f (Real.sqrt (1+ε))-u
  have E (x y : I) : edgeW v f x y = (u + b*A x y) - (if x=y then u else 0) := by
    by_cases hx : x=y
    · subst y; simp [edgeW,h.loopless]
    have hd := hD x y hx
    rw [edgeW,if_neg hx,if_neg hx,sub_zero,←Real.sqrt_sq (show 0 ≤ dist (v x) (v y) from dist_nonneg),hd]
    rcases h.binary x y with e|e
    · simp [e,u]
    · simp [e,b] <;> ring
  simp only [E,sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,h.row]
  simp
def oppWeight (v : I → V) (q : ℕ) (i : I) :=
  ∑ x : {x // x ≠ i}, ∑ y : {y // y ≠ i}, edgeW v (· ^ q) x y
def PerimPoint (v : I → V) (q : ℕ) :=
  comb (fun i => oppWeight v q i / ∑ j, oppWeight v q j) v
lemma uniform_opp {v : I → V} (hu : VertexUniform v) (q : ℕ) (i j : I) :
    oppWeight v q i = oppWeight v q j := by
  let F := edgeW v (· ^ q)
  have sym (a b : I) : F a b = F b a := by
    simp only [F,edgeW,dist_comm (v a) (v b),eq_comm (a:=a) (b:=b)]
  have del (p : I) : (∑ a, ∑ b, F a b) = 2*(∑ b,F p b) + oppWeight v q p := by
    have hp : (∑ x : {x // x ≠ p}, F x p) = ∑ b,F p b := by
      rw [Fintype.sum_eq_add_sum_subtype_ne (F p) p,show F p p=0 by simp [F,edgeW],zero_add]
      exact Finset.sum_congr rfl fun x _ => sym x p
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun a => ∑ b, F a b) p]
    have row (x : {x // x ≠ p}) : (∑ b,F x b) = F x p + ∑ y : {y // y ≠ p}, F x y :=
      Fintype.sum_eq_add_sum_subtype_ne _ p
    simp_rw [row]
    rw [sum_add_distrib,hp]
    change _ = _ + ∑ x : {x // x ≠ p}, ∑ y : {y // y ≠ p}, F x y
    ring
  have h : (∑ b,F i b) = ∑ b,F j b := hu _ i j
  linarith [del i,del j]
lemma perim_bary {v : I → V} (hu : VertexUniform v) (q : ℕ)
    (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : Function.Injective v) : PerimPoint v q = bary v := by
  have pos : 0 < oppWeight v q a := by
    have nn (x y : I) : 0 ≤ edgeW v (· ^ q) x y := by unfold edgeW; split <;> positivity
    unfold oppWeight
    refine Finset.sum_pos' (s:=Finset.univ) (f:=fun x : {x : I // x ≠ a} =>
      ∑ y : {y : I // y ≠ a},edgeW v (· ^ q) x.val y.val)
      (fun x _=>Finset.sum_nonneg fun y _=>nn x.val y.val) ?_
    refine ⟨⟨b,hab.symm⟩,mem_univ _,Finset.sum_pos' (s:=Finset.univ)
      (f:=fun y : {y : I // y≠a}=>edgeW v (· ^ q) b y.val) (fun y _=>nn b y.val) ?_⟩
    refine ⟨⟨c,hac.symm⟩,mem_univ _,?_⟩
    change 0 < edgeW v (· ^ q) b c
    rw [edgeW,if_neg hbc]
    exact pow_pos (dist_pos.mpr (hv.ne hbc)) _
  have den : (∑ j, oppWeight v q j) = (Fintype.card I : ℝ)*oppWeight v q a := by
    trans ∑ _j : I, oppWeight v q a
    · exact Finset.sum_congr rfl fun j _ => uniform_opp hu q j a
    · rw [sum_const,nsmul_eq_mul,card_univ]
  unfold PerimPoint bary
  apply congrArg (fun w => comb w v)
  funext i
  rw [den,uniform_opp hu q i a]
  unfold gw
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp
end
end Edmonds
