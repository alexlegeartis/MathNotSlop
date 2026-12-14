import GridEars
import PadClose

namespace OSP.HeilbronnRounding
open scoped BigOperators

noncomputable def gridDir (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  onDiamond ((i.val:ℝ)*(4/(n:ℝ)))

theorem gridDir_next {n : ℕ} [NeZero n] (i : Fin n) :
    gridDir n (i+1) = onDiamond ((i.val:ℝ)*(4/(n:ℝ))+4/(n:ℝ)) := by
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hv : (i+1).val=(i.val+1)%n := by
    by_cases H : n=1
    · subst n
      simp
    · have Hn : 1<n := by have := NeZero.ne n; omega
      simp [Fin.add_def, Nat.mod_eq_of_lt Hn]
  unfold gridDir
  rw [hv]
  by_cases H : i.val+1<n
  · rw [Nat.mod_eq_of_lt H]
    congr 1
    push_cast
    ring
  · have E : i.val+1=n := by have := i.isLt; omega
    have E' : (i.val:ℝ)+1=n := by exact_mod_cast E
    have EE : (i.val:ℝ)*(4/(n:ℝ))+4/(n:ℝ)=4 := by
      calc
        _ = ((i.val:ℝ)+1)*(4/(n:ℝ)) := by ring
        _ = _ := by rw [E']; field_simp
    rw [E,Nat.mod_self,EE]
    norm_num [onDiamond,dx,dy,ramp,max_def]

theorem abs_sum_change {ι : Type*} [Fintype ι] (u l : ι→ℝ)
    (hu : ∀i, |u i|≤1) (hl : ∀i,0≤l i) :
    |∑ i,l i*u i| ≤ ∑ i,l i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_ )
  rw [abs_mul,abs_of_nonneg (hl i)]
  simpa using mul_le_mul_of_nonneg_left (hu i) (hl i)

theorem weighted_abs_change {ι : Type*} [Fintype ι] (u l : ι→ℝ)
    (hu : ∀i, |u i|≤1) (hl : ∀i,1≤l i) :
    (∑ i,|l i*u i|) ≤ (∑ i,|u i|)+ ∑ i,(l i-1) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (by linarith [hl i])]
  have K := mul_le_mul_of_nonneg_left (hu i) (sub_nonneg.mpr (hl i))
  nlinarith only [K]

theorem exact_grid_chain (n : ℕ) (hn : 16≤n) :
    let _ : NeZero n := ⟨by omega⟩
    let Δ : ℝ := 4/(n:ℝ)
    ∃ L : Fin n→ℝ, (∀i,1≤L i) ∧ (∑ i,L i*(gridDir n i).1)=0 ∧
      (∑ i,L i*(gridDir n i).2)=0 ∧
      (∀i, Δ ≤ L i*L (i+1)*cross (gridDir n i) (gridDir n (i+1))) ∧
      ((∑ i,|L i*(gridDir n i).1|)≤(n:ℝ)/2+56*Δ) ∧
      ((∑ i,|L i*(gridDir n i).2|)≤(n:ℝ)/2+56*Δ) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let Δ : ℝ := 4/(n:ℝ)
  let u : Fin n→ℝ × ℝ := gridDir n
  let C : Fin 4→Fin n := fun j=>⟨corner_index n j,corner_index_lt hn j⟩
  have hN : (16:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by linarith
  have hD : 0<Δ := by dsimp [Δ]; positivity
  have hD4 : Δ≤1/4 := (div_le_iff₀ hp).2 (by linarith only [hN])
  have hgrid : (n:ℝ)*Δ=4 := by dsimp [Δ]; field_simp
  have hu (i : Fin n) : unitBox (u i) := by
    apply boxed_grid
    · exact mul_nonneg (by positivity : 0≤(i.val:ℝ)) hD.le
    · change (i.val:ℝ)*Δ≤4
      rw [← hgrid]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hD.le
  have near (j : Fin 4) : move (u (C j)) (corner j)≤Δ := corner_index_near hn j
  obtain ⟨l,hl,hmark,hpadding⟩ := padding_cost (crossingSet n) hD.le hD4
    ((crossing_set_small n).trans (by decide))
  obtain ⟨L,hL,hx,hy,hclosing⟩ := close_edge_list u l C hD4 hu near
  have hweights (i : Fin n) : 1≤L i := (hl i).trans (hL i)
  obtain ⟨sx,sy,ax,ay⟩ := diamond_sample_stats n Δ hD hgrid
  have xy₁ : |∑ i,l i*(u i).1|≤5*Δ := by
    have E : ∑ i,l i*(u i).1 = (∑ i,(u i).1)+∑ i,(l i-1)*(u i).1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have P := abs_sum_change (fun i=>(u i).1) (fun i=>l i-1)
      (fun i=>(hu i).1) (fun i=>sub_nonneg.mpr (hl i))
    have S : |∑ i,(u i).1|≤Δ := by
      change |(∑ i : Fin n, dx ((i.val:ℝ)*Δ))|≤Δ
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => dx ((i:ℝ)*Δ))]
      exact sx
    rw [E]
    exact (abs_add_le _ _).trans (by linarith only [P,S,hpadding])
  have xy₂ : |∑ i,l i*(u i).2|≤5*Δ := by
    have E : ∑ i,l i*(u i).2 = (∑ i,(u i).2)+∑ i,(l i-1)*(u i).2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have P := abs_sum_change (fun i=>(u i).2) (fun i=>l i-1)
      (fun i=>(hu i).2) (fun i=>sub_nonneg.mpr (hl i))
    have S : |∑ i,(u i).2|≤Δ := by
      change |(∑ i : Fin n, dy ((i.val:ℝ)*Δ))|≤Δ
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => dy ((i:ℝ)*Δ))]
      exact sy
    rw [E]
    exact (abs_add_le _ _).trans (by linarith only [P,S,hpadding])
  have HL : (∑ i,(L i-1))≤44*Δ := by
    have E : (∑ i,(L i-1))=(∑ i,(L i-l i))+(∑ i,(l i-1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    rw [E]
    linarith only [xy₁,xy₂,hclosing,hpadding]
  refine ⟨L,hweights,hx,hy,?_,?_,?_⟩
  · intro i
    let t : ℝ := (i.val:ℝ)*Δ
    have h4 : t+Δ≤4 := by
      have H : (i.val:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      have P := mul_le_mul_of_nonneg_right H hD.le
      dsimp [t]; rw [hgrid] at P; linarith only [P]
    have H := grid_det t Δ (by dsimp [t]; positivity) hD hD4 h4
    change Δ≤L i*L (i+1)*cross (gridDir n i) (gridDir n (i+1))
    rw [gridDir_next]
    change Δ≤L i*L (i+1)*cross (onDiamond t) (onDiamond (t+Δ))
    by_cases h : cornerCross t Δ
    · have his : i∈crossingSet n := by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact padded_ear hD.le hD4 H.1 ((hmark i his).trans (hL i)) (hweights (i+1))
    · rw [H.2 h]
      have W : 1 ≤ L i*L (i+1) :=
        one_le_mul_of_one_le_of_one_le (hweights i) (hweights (i+1))
      exact le_mul_of_one_le_left hD.le W
  · have P := weighted_abs_change (fun i=>(u i).1) L (fun i=>(hu i).1) hweights
    have S : |(∑ i,|(u i).1|)-(n:ℝ)/2|≤Δ := by
      change |(∑ i : Fin n, |dx ((i.val:ℝ)*Δ)|)- (n:ℝ)/2|≤Δ
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => |dx ((i:ℝ)*Δ)|)]
      exact ax
    change (∑ i,|L i*(u i).1|) ≤ (n:ℝ)/2+56*Δ
    linarith only [P,HL,(abs_le.mp S).2,hD]
  · have P := weighted_abs_change (fun i=>(u i).2) L (fun i=>(hu i).2) hweights
    have S : |(∑ i,|(u i).2|)-(n:ℝ)/2|≤Δ := by
      change |(∑ i : Fin n, |dy ((i.val:ℝ)*Δ)|)- (n:ℝ)/2|≤Δ
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => |dy ((i:ℝ)*Δ)|)]
      exact ay
    change (∑ i,|L i*(u i).2|) ≤ (n:ℝ)/2+56*Δ
    linarith only [P,HL,(abs_le.mp S).2,hD]

#print axioms exact_grid_chain
end OSP.HeilbronnRounding
