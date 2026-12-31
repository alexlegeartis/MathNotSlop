import StarMetric
import RegularSimplex
import Centroid
namespace BBN
open Matrix Finset
open scoped RealInnerProductSpace BigOperators

noncomputable def leafValue (d : Nat) : ℝ :=
    Real.sqrt ((d+1:ℝ)*2^d)/(Nat.factorial d:ℝ)
noncomputable def globalValue (d : Nat) : ℝ :=
    Real.sqrt ((d+1:ℝ)*((d+1:ℝ)/(d:ℝ))^d)/(Nat.factorial d:ℝ)

theorem volume_le_sqrt_bound {d : Nat} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin (d+1)→E) (C : ℝ) (h : rawVolume p^2≤C) :
    volume p≤Real.sqrt C/(Nat.factorial d:ℝ) := by
  have H := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (raw_nonneg p)] at H
  exact div_le_div_of_nonneg_right H (factorial_pos d).le

theorem volume_eq_sqrt_bound {d : Nat} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin (d+1)→E) (C : ℝ) (h : rawVolume p^2=C) :
    volume p=Real.sqrt C/(Nat.factorial d:ℝ) := by rw [←h,Real.sqrt_sq (raw_nonneg p),volume]

theorem star_leaf_IV (d : Nat) (hd : 0<d) :
    IV d (leaf d)=leafValue d := by
  apply le_antisymm
  · apply IV_le
    intro p hp
    apply volume_le_sqrt_bound
    apply diameter_raw_bound
    intro i j
    have H := hp i j
    change dist (p i) (p j)≤starDist (some i) (some j) at H
    rw [dist_eq_norm] at H
    exact H.trans (by simp [starDist]; split_ifs <;> norm_num)
  · let p := regularPoints d (Real.sqrt 2)
    have h : ∀ i j, dist (p i) (p j)≤dist (leaf d i) (leaf d j) := by
      intro i j
      rw [leaf,star_dist_some_some]
      by_cases hij : i=j
      · subst j; simp
      · rw [if_neg hij,dist_eq_norm]
        have H := regularPoints_dist_sq d (Real.sqrt 2) i j hij
        rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at H
        change ‖p i-p j‖≤2
        nlinarith [norm_nonneg (p i-p j),H]
    have H := arbitrary_tuple_le_IV d hd (leaf d) p h
    have hsq := regularPoints_raw_sq d (Real.sqrt 2) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hsq
    rw [volume_eq_sqrt_bound p _ hsq] at H
    exact H

noncomputable def orthSimplex (d : Nat) : Fin (d+1)→ED d :=
    Fin.cases 0 (eVec d)

theorem orthSimplex_volume (d : Nat) : volume (orthSimplex d)=1/(Nat.factorial d:ℝ) := by
  have H : edges (orthSimplex d)=eVec d := by funext i; simp [edges,orthSimplex]
  have He : Matrix.gram ℝ (edges (orthSimplex d))=1 := by
    rw [H]
    exact Matrix.gram_eq_one_iff_orthonormal.mpr EuclideanSpace.orthonormal_single
  simp [volume,rawVolume,He]

theorem star_centerFirst_IV (d : Nat) (hd : 0<d) (i : Fin (d+1)) :
    IV d (centerFirst d i)=1/(Nat.factorial d:ℝ) := by
  apply le_antisymm
  · apply IV_le
    intro p hp
    have H := volume_norm_edge_bound d hd p 1 (by norm_num) (fun j=>by
      have hh := hp j.succ 0
      simpa [edges,centerFirst,dist_eq_norm,star_dist_some_none] using hh)
    simpa using H
  · rw [←orthSimplex_volume d]
    apply volume_le_IV d hd (centerFirst d i) (orthSimplex d)
    intro x y
    refine Fin.cases ?_ (fun u=>?_) x
    · refine Fin.cases ?_ (fun v=>?_) y
      · simp
      · simp [orthSimplex,centerFirst,star_dist_none_some,dist_eq_norm,eVec_norm]
    · refine Fin.cases ?_ (fun v=>?_) y
      · simp [orthSimplex,centerFirst,star_dist_some_none,dist_eq_norm,eVec_norm]
      · simp only [orthSimplex,centerFirst,Fin.cases_succ,star_dist_some_some]
        by_cases h : u=v
        · subst v; simp
        · rw [if_neg (fun H =>h (Fin.succAbove_right_injective H)),dist_eq_norm]
          nlinarith [eVec_dist_sq d u v h,norm_nonneg (eVec d u-eVec d v)]

theorem star_replacement_IV (d : Nat) (hd : 0<d) (i : Fin (d+1)) :
    IV d (replacement d i)=1/(Nat.factorial d:ℝ) := by
  have H := IV_perm d hd (replacement d i) (centerPerm d i)
  rw [replacement_center_first,star_centerFirst_IV d hd i] at H
  exact H.symm

noncomputable def starRadius (d : Nat) : ℝ := Real.sqrt ((d+1:ℝ)/(d:ℝ))

theorem starRadius_sq (d : Nat) (hd : 0<d) : starRadius d^2=(d+1:ℝ)/(d:ℝ) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  exact Real.sq_sqrt (by positivity)

noncomputable def starEmbedding (d : Nat) : Star d→ED (d+1)
  | none=>0
  | some i=>centeredPoints d (starRadius d) i

theorem starEmbedding_norm (d : Nat) (hd : 0<d) (i : Fin (d+1)) :
    ‖starEmbedding d (some i)‖=1 := by
  change ‖centeredPoints d (starRadius d) i‖=1
  have H := centeredPoints_norm_sq d (starRadius d) i
  rw [starRadius_sq d hd] at H
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he : ((d+1:ℝ)/(d:ℝ))*((d:ℝ)/(d+1:ℝ))=1 := by field_simp
  rw [he] at H
  nlinarith [norm_nonneg (centeredPoints d (starRadius d) i)]

theorem starEmbedding_contract (d : Nat) (hd : 0<d) : Contract (starEmbedding d) := by
  intro x y
  cases x <;> cases y
  · simp
  · rename_i i
    simp [starEmbedding,star_dist_none_some,dist_eq_norm]
    exact (starEmbedding_norm d hd i).le
  · rename_i i
    simp [starEmbedding,star_dist_some_none,dist_eq_norm]
    exact (starEmbedding_norm d hd i).le
  · rename_i i j
    rw [star_dist_some_some]
    by_cases h : i=j
    · subst j; simp
    · rw [if_neg h,dist_eq_norm]
      change ‖centeredPoints d (starRadius d) i-centeredPoints d (starRadius d) j‖≤2
      have H := centeredPoints_dist_sq d (starRadius d) i j h
      rw [starRadius_sq d hd] at H
      have hd' : (1:ℝ)≤d := by exact_mod_cast hd
      have he : ((d+1:ℝ)/(d:ℝ))≤2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      nlinarith [norm_nonneg (centeredPoints d (starRadius d) i-centeredPoints d (starRadius d) j)]

theorem star_global_AV (d : Nat) (hd : 0<d) :
    AV d (leaf d)=globalValue d := by
  apply le_antisymm
  · apply AV_le
    intro f hf
    let p : Fin (d+1)→ED d := fun i=>f (some i)-f none
    have h : ∀ i, ‖p i‖≤1 := by
      intro i
      simpa [p,dist_eq_norm,star_dist_some_none] using hf (some i) none
    have H := centered_ball_raw_bound hd p h
    have he : rawVolume p=rawVolume (f ∘ leaf d) := raw_translate (f ∘ leaf d) (f none)
    rw [he] at H
    exact volume_le_sqrt_bound _ _ H
  · have H := arbitrary_volume_le_AV d hd (leaf d) (starEmbedding d) (starEmbedding_contract d hd)
    change volume (centeredPoints d (starRadius d))≤_ at H
    have hsq := centeredPoints_raw_sq d (starRadius d) (Real.sqrt_nonneg _)
    rw [starRadius_sq d hd] at hsq
    rw [volume_eq_sqrt_bound _ _ hsq] at H
    exact H

#print axioms star_leaf_IV
#print axioms star_global_AV
#print axioms star_replacement_IV
end BBN
