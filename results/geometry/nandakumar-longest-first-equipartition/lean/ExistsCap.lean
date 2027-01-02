import Core
open Finset
namespace GreedyCut
lemma cap_exists {n : ℕ} (v : Fin n → Pt) (hn : 3 ≤ n) {a : ℝ}
    (ha : 0 < a) (hu : a < polygon2 v) : ∃ i j s t, admissible v a i j s t := by
  let i : Fin n := ⟨0,by omega⟩
  let g := fun k : Fin n => det (v k) (v (next k))
  have iv : i.val = 0 := rfl
  have nv (j : Fin n) (h : j.val+1 < n) : (next j).val = j.val+1 :=
    Nat.mod_eq_of_lt h
  have antisym (x y : Pt) : det x y = -det y x := by unfold det; ring
  have self (x : Pt) : det x x = 0 := by unfold det; ring
  have start (j : Fin n) (h : i < j) :
      cap2 v i j 0 0 = (∑ k ∈ univ.filter (fun k : Fin n => k<j), g k) + det (v j) (v i) := by
    have eq : univ.filter (fun k : Fin n => k<j) =
        insert i (univ.filter (fun k : Fin n => i<k ∧ k<j)) := by
      ext k; simp; omega
    rw [eq,sum_insert (by simp)]
    simp [cap2,edge_zero,self,g]
  have stop (j : Fin n) (h : i < j) :
      cap2 v i j 0 1 = (∑ k ∈ univ.filter (fun k : Fin n => k≤j), g k) + det (v (next j)) (v i) := by
    have eq : univ.filter (fun k : Fin n => k≤j) =
        insert j (insert i (univ.filter (fun k : Fin n => i<k ∧ k<j))) := by
      ext k; simp; omega
    rw [eq,sum_insert (by simp [ne_of_gt h]),sum_insert (by simp)]
    simp [cap2,edge_zero,edge_one,g] <;> ring
  by_contra h
  have small (j : Fin n) (ij : i<j) (p : cap2 v i j 0 0 < a) : cap2 v i j 0 1 < a := by
    by_contra! b
    have ct : Continuous (fun t : ℝ => cap2 v i j 0 t) :=
      (cap_cont v i j).comp (continuous_const.prodMk continuous_id)
    obtain ⟨t,ht,et⟩ := intermediate_value_Icc zero_le_one ct.continuousOn
      (show a ∈ Set.Icc (cap2 v i j 0 0) (cap2 v i j 0 1) from ⟨p.le,b⟩)
    exact h ⟨i,j,0,t,ij,⟨le_rfl,zero_le_one⟩,ht,Or.inl et⟩
  have all (m : ℕ) (hm : m+1<n) : cap2 v i ⟨m+1,hm⟩ 0 1 < a := by
    induction m with
    | zero =>
      have e : (⟨0+1,hm⟩ : Fin n) = next i := Fin.ext (by rw [nv i (by omega)] <;> simp [iv])
      rw [e]
      have r := nv i (by omega)
      apply small _ (by omega)
      have z : univ.filter (fun k : Fin n => i<k ∧ k<next i) = ∅ := by ext; simp <;> omega
      simp only [cap2,z,sum_empty,edge_zero,self,add_zero]
      rw [antisym (v (next i)),add_neg_cancel]
      exact ha
    | succ m ih =>
      let j : Fin n := ⟨m+1,by omega⟩
      have vj : j.val=m+1 := rfl
      have nj := nv j (by omega)
      have e : (⟨m+1+1,hm⟩ : Fin n) = next j := Fin.ext nj.symm
      rw [e]
      apply small _ (by omega)
      rw [start _ (by omega)]
      have t : cap2 v i j 0 1 < a := ih (by omega)
      rw [stop _ (by omega)] at t
      have z : univ.filter (fun k : Fin n => k<next j) =
          univ.filter (fun k : Fin n => k≤j) := by ext; simp <;> omega
      rwa [z]
  let j : Fin n := ⟨n-2+1,by omega⟩
  have jv : j.val=n-2+1 := rfl
  have last : cap2 v i j 0 1 < a := all (n-2) (by omega)
  have z : univ.filter (fun k : Fin n => k≤j) = univ := by ext; simp <;> omega
  have nj : next j = i := by
    apply Fin.ext
    change (j.val+1)%n = i.val
    rw [show j.val+1=n by omega,Nat.mod_self,iv]
  rw [stop _ (by omega),z,nj,self,add_zero] at last
  exact hu.not_ge last.le
end GreedyCut
