import UpperChain
import Span
namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem prefix_edge {n : ℕ} [NeZero n] (hn : 2≤n) (f : Fin n→ℝ) (h : ∑ j,f j=0) (i : Fin n) :
    (∑ j ∈ (Finset.univ.filter (fun j : Fin n => j < i+1)), f j) -
    (∑ j ∈ (Finset.univ.filter (fun j : Fin n => j < i)), f j)=f i := by
  classical
  have Hn : 1<n := by omega
  let T := Finset.univ.filter (fun j : Fin n => j < i)
  have hv : (i+1).val=(i.val+1)%n := by simp [Fin.add_def,Nat.mod_eq_of_lt Hn]
  by_cases hf : i.val+1<n
  · have hv' : (i+1).val=i.val+1 := by simpa only [Nat.mod_eq_of_lt hf] using hv
    have E : Finset.univ.filter (fun j : Fin n => j < i+1) = insert i T := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,T]
      change (j.val<(i+1).val ↔ j=i ∨ (j.val < i.val))
      rw [hv']
      have := Fin.ext_iff (a:=j) (b:=i)
      omega
    rw [E,Finset.sum_insert]
    · ring
    · simp [T]
  · have hv' : (i+1).val=0 := by rw [hv,show i.val+1=n by have := i.isLt; omega,Nat.mod_self]
    have Z : Finset.univ.filter (fun j : Fin n => j < i+1) = ∅ := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
      change (j.val<(i+1).val ↔ False)
      simp [hv']
    have E : insert i T = Finset.univ := by
      ext j
      simp only [Finset.mem_insert,Finset.mem_univ,Finset.mem_filter,true_and,T,iff_true]
      change j=i ∨ (j.val < i.val)
      have := Fin.ext_iff (a:=j) (b:=i)
      have := j.isLt
      have := i.isLt
      omega
    have ins : i∉T := by simp [T]
    have H : f i+∑ j∈T,f j=0 := by rw [← Finset.sum_insert ins,E,h]
    rw [Z,Finset.sum_empty]
    change 0-∑ j∈T,f j=f i
    linarith only [H]

def difference (u v:ℝ × ℝ) : ℝ × ℝ := (u.1-v.1,u.2-v.2)
noncomputable def scaleVert (B a b:ℝ) (u:ℝ × ℝ) : ℝ × ℝ := (u.1/B+a,u.2/B+b)

theorem vertex_edge {n : ℕ} [NeZero n] (hn : 2≤n) (e : Fin n→ℝ × ℝ)
    (hx : ∑ i,(e i).1=0) (hy : ∑ i,(e i).2=0) (i : Fin n) :
    difference (gridVertex n e (i+1)) (gridVertex n e i)=e i := by
  apply Prod.ext
  · exact prefix_edge hn _ hx i
  · exact prefix_edge hn _ hy i

theorem scaled_cross (B a b : ℝ) (x y z w : ℝ × ℝ) (hB : B≠0) :
    cross (difference (scaleVert B a b y) (scaleVert B a b x))
      (difference (scaleVert B a b w) (scaleVert B a b z)) =
    cross (difference y x) (difference w z) / B^2 := by
  unfold cross difference scaleVert
  simp
  field_simp


theorem unit_square_grid_with_ears (n : ℕ) (hn : 16≤n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ v : Fin n→ℝ×ℝ, (∀ i, (v i).1∈Set.Icc 0 1 ∧ (v i).2∈Set.Icc 0 1) ∧
      (∀ i, 32/(n:ℝ)^3*(1+448/(n:ℝ)^2)⁻¹^2 ≤
        cross (difference (v (i+1)) (v i)) (difference (v ((i+1)+1)) (v (i+1)))/2) := by
  letI : NeZero n := ⟨by omega⟩
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let Δ : ℝ := 4/(n:ℝ)
  let B : ℝ := (n:ℝ)/4+28*Δ
  have hB : 0<B := by dsimp [B,Δ]; positivity
  obtain ⟨L,hl,hx,hy,hears,hsx,hsy⟩ := exact_grid_chain n hn
  let e : Fin n→ℝ×ℝ := fun i=>(L i*(gridDir n i).1,L i*(gridDir n i).2)
  obtain ⟨a,b,hab⟩ := translate_into_square e B hB hx hy
    (by dsimp [e,B,Δ]; linarith only [hsx]) (by dsimp [e,B,Δ]; linarith only [hsy])
  refine ⟨fun i=>scaleVert B a b (gridVertex n e i),hab,?_⟩
  intro i
  rw [scaled_cross _ _ _ _ _ _ _ hB.ne',vertex_edge (by omega) e hx hy i,
    vertex_edge (by omega) e hx hy (i+1)]
  have H : cross (e i) (e (i+1)) = L i*L (i+1)*cross (gridDir n i) (gridDir n (i+1)) := by
    dsimp [e,cross]
    ring
  rw [H]
  have E : 32/(n:ℝ)^3*(1+448/(n:ℝ)^2)⁻¹^2 = Δ/B^2/2 := by
    dsimp [B,Δ]
    have K : (1+(448:ℝ)/(n:ℝ)^2) ≠ 0 := by positivity
    field_simp [hp.ne',K]
    <;> ring
  rw [E]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hears i) (by positivity)) (by norm_num)

#print axioms vertex_edge
#print axioms unit_square_grid_with_ears
end OSP.HeilbronnRounding
