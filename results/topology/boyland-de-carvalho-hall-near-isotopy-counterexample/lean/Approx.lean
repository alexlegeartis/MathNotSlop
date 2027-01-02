import BaseObstruction
import Helpers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Fin.Rotate
namespace NearIso
open Set Filter Topology
noncomputable def subdiv (t : I) (m : ℕ) (j : Fin (m+1)) : I :=
  ⟨(1-(j.val:ℝ)/(m:ℝ))*t.val, ⟨mul_nonneg (sub_nonneg.mpr (by
      by_cases hm:m=0
      · simp [hm]
      · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm)]
        have H : j.val ≤ m := by omega
        simpa using (show (j.val:ℝ) ≤ (m:ℝ) by exact_mod_cast H))) t.property.1,
      (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) t.property.1).trans (by simpa using t.property.2)⟩⟩
lemma subdiv_zero t m : subdiv t m 0 = t := by apply Subtype.ext; simp [subdiv]
lemma subdiv_last t {m : ℕ} (hm : 0 < m) : subdiv t m (Fin.last m) = t0 := by
  apply Subtype.ext
  simp [subdiv,t0,show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne']
lemma subdiv_step t {m j : ℕ} (hj : j < m) :
    dist (subdiv t m ⟨j,by omega⟩) (subdiv t m ⟨j+1,by omega⟩) ≤ (1:ℝ)/m := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  change |(1-(j:ℝ)/m)*t.val-(1-((j+1:ℕ):ℝ)/m)*t.val| ≤ _
  push_cast
  have E : (1-(j:ℝ)/m)*t.val-(1-((j:ℝ)+1)/m)*t.val = t.val/m := by ring
  rw [E,abs_of_nonneg (div_nonneg t.property.1 hm.le)]
  exact div_le_div_of_nonneg_right t.property.2 hm.le
noncomputable def nodes (t : I) (N m : ℕ) (i : Fin ((N+m+1)+1)) : X :=
  if h : i.val ≤ N then z (N-i.val)
  else grid (N+(i.val-(N+1))) (subdiv t m ⟨i.val-(N+1),by omega⟩)
lemma nodes_chain (t : I) (N m i : ℕ) (hi : i ≤ N) :
    nodes t N m ⟨i,by omega⟩ = z (N-i) := by simp [nodes,hi]
lemma nodes_grid (t : I) (N m j : ℕ) (hj : j ≤ m) :
    nodes t N m ⟨N+1+j,by omega⟩ = grid (N+j) (subdiv t m ⟨j,by omega⟩) := by
  have H : ¬ N+1+j ≤ N := by omega
  have E : N+1+j-(N+1)=j := by omega
  simp [nodes,H,E]
lemma nodes_iso t N m (i : Fin ((N+m+1)+1)) : IsOpen ({nodes t N m i} : Set X) := by
  unfold nodes
  split
  · exact z_iso _
  · exact isolated_of_pos _ (grid_pos _ _)
lemma nodes_inj t N m : Function.Injective (nodes t N m) := by
  intro i j e
  apply Fin.ext
  unfold nodes at e
  split at e <;> split at e
  · have H := z_inj e
    omega
  · exfalso
    exact grid_ne_z _ _ _ e.symm
  · exfalso
    exact grid_ne_z _ _ _ e
  · have E := congrArg (fun x : X=>x.val.2) e
    change h (N+(i.val-(N+1))) = h (N+(j.val-(N+1))) at E
    have H := h_anti.injective E
    omega
lemma nodes_out_chain t N m (k : ℕ) (hk : k>N) : z k ∉ range (nodes t N m) := by
  rintro ⟨i,hi⟩
  unfold nodes at hi
  split at hi
  · have E := z_inj hi
    omega
  · exact grid_ne_z _ _ _ hi
lemma grid_not_chain n s : grid n s ∉ range z := by
  rintro ⟨j,E⟩
  exact grid_ne_z _ _ _ E.symm
lemma approximate (t : I) (ε : ℝ) (he : 0 < ε) : ∃ g : X ≃ₜ X, dist g.toContinuousMap (f t) < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε/8)))
  obtain ⟨m,hm0,hm⟩ : ∃ m : ℕ, 0 < m ∧ (1:ℝ)/m < ε/4 := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (Iio_mem_nhds (by positivity : 0 < ε/4)))
    exact ⟨m+1,by omega,hm (m+1) (by omega)⟩
  obtain ⟨g,G,fix⟩ := ConeObstruction.cycleHomeo (nodes t N m) (nodes_inj t N m) (nodes_iso t N m) (finRotate ((N+m+1)+1))
  have small (i : ℕ) (hi : N ≤ i) : h i < ε/8 := hN i hi
  have zg : dist (z N) (base t0) = h N := by
    change max (dist (0:ℝ) 0) (dist (h N) 0) = _
    simp [Real.dist_eq,(h_pos _).le]
  have next (i : ℕ) (hi : i < N+m+1) :
      g (nodes t N m ⟨i,by omega⟩) = nodes t N m ⟨i+1,by omega⟩ := by
    rw [G,finRotate_of_lt hi]
  have last : g (nodes t N m ⟨N+m+1,by omega⟩) = nodes t N m 0 := by
    rw [G,finRotate_last']
    exact congrArg (nodes t N m) (Fin.ext (by simp))
  have chain (k : ℕ) (hk : k ≤ N) : g (z k) =
      if k=0 then grid N (subdiv t m 0) else z (k-1) := by
    have H := next (N-k) (by omega)
    rw [nodes_chain t N m (N-k) (by omega),show N-(N-k)=k by omega] at H
    by_cases E:k=0
    · subst k
      simp only [Nat.sub_zero,if_pos rfl] at H ⊢
      have e0 : nodes t N m ⟨N+1,by omega⟩ = grid N (subdiv t m 0) := by
        have e : (⟨0,by omega⟩ : Fin (m+1))=0 := Fin.ext (by simp)
        simpa only [Nat.add_zero,e] using nodes_grid t N m 0 (Nat.zero_le _)
      exact H.trans e0
    · rw [nodes_chain t N m (N-k+1) (by omega),show N-(N-k+1)=k-1 by omega] at H
      simpa [E] using H
  have link (j : ℕ) (hj : j<m) :
      g (grid (N+j) (subdiv t m ⟨j,by omega⟩)) =
      grid (N+(j+1)) (subdiv t m ⟨j+1,by omega⟩) := by
    have H := next (N+1+j) (by omega)
    simpa only [nodes_grid t N m j (by omega),show N+1+j+1=N+1+(j+1) by omega,
      nodes_grid t N m (j+1) (by omega)] using H
  have endlink : g (grid (N+m) (subdiv t m (Fin.last m))) = z N := by
    have eM : nodes t N m ⟨N+m+1,by omega⟩ = grid (N+m) (subdiv t m (Fin.last m)) := by
      have ei : (⟨N+m+1,by omega⟩ : Fin ((N+m+1)+1)) = ⟨N+1+m,by omega⟩ :=
        Fin.ext (by change N+m+1 = N+1+m; omega)
      rw [ei]
      exact nodes_grid t N m m le_rfl
    have eZ : nodes t N m 0 = z N := by
      have e : (⟨0,by omega⟩ : Fin (N+m+1+1))=0 := Fin.ext (by simp)
      simpa only [Nat.sub_zero,e] using nodes_chain t N m 0 (Nat.zero_le _)
    exact (congrArg g eM.symm).trans (last.trans eZ)
  refine ⟨g,lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0≤ε/2)).mpr ?_) (by linarith)⟩
  intro x
  change dist (g x) (move t x) ≤ ε/2
  by_cases hx : x ∈ range (nodes t N m)
  · obtain ⟨i,rfl⟩ := hx
    by_cases hi : i.val ≤ N
    · rw [show nodes t N m i=z (N-i.val) by exact nodes_chain _ _ _ _ hi]
      let k := N-i.val
      change dist (g (z k)) (move t (z k)) ≤ _
      rw [chain k (by dsimp [k]; omega)]
      by_cases e:k=0
      · rw [e,if_pos rfl,move_zero,subdiv_zero]
        exact (grid_dist N t).trans ((small N le_rfl).le.trans (by linarith))
      · obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero e
        rw [el]
        simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,move_succ,dist_self]
        positivity
    · let j := i.val-(N+1)
      have hj : j≤m := by dsimp [j]; omega
      have E : nodes t N m i = grid (N+j) (subdiv t m ⟨j,by omega⟩) := by
        have E' : i = ⟨N+1+j,by omega⟩ := Fin.ext (by dsimp [j]; omega)
        exact (congrArg (nodes t N m) E').trans (nodes_grid t N m j hj)
      rw [E,move_fixed _ _ (grid_not_chain _ _)]
      by_cases hj' : j=m
      · have eg : grid (N+j) (subdiv t m ⟨j,by omega⟩) =
            grid (N+m) (subdiv t m (Fin.last m)) := by
          have ej : (⟨j,by omega⟩ : Fin (m+1)) = Fin.last m := Fin.ext hj'
          rw [ej,hj']
        rw [eg,endlink,subdiv_last _ hm0]
        calc
          dist (z N) (grid (N+m) t0) ≤
              dist (z N) (base t0)+dist (base t0) (grid (N+m) t0) := dist_triangle _ _ _
          _ ≤ ε/2 := by rw [zg,dist_comm (base t0)]; have A:=grid_dist (N+m) t0; have B:=small N le_rfl; have C:=small (N+m) (by omega); linarith
      · have hjlt : j<m := lt_of_le_of_ne hj hj'
        rw [link j hjlt]
        let u := subdiv t m ⟨j,by omega⟩
        let v := subdiv t m ⟨j+1,by omega⟩
        change dist (grid (N+(j+1)) v) (grid (N+j) u) ≤ _
        have A := grid_dist (N+(j+1)) v
        have B := grid_dist (N+j) u
        have C : dist (base v) (base u) ≤ (1:ℝ)/m := by rw [base_dist,dist_comm]; exact subdiv_step t hjlt
        have S1 := small (N+j) (by omega)
        have S2 := small (N+(j+1)) (by omega)
        have H1 := dist_triangle (grid (N+(j+1)) v) (base v) (grid (N+j) u)
        have H2 := dist_triangle (base v) (base u) (grid (N+j) u)
        rw [dist_comm (base u) (grid (N+j) u)] at H2
        linarith
  · rw [fix x hx]
    by_cases H : x ∈ range z
    · obtain ⟨k,rfl⟩ := H
      have hk : N < k := by
        by_contra! H
        exact hx ⟨⟨N-k,by omega⟩,by rw [nodes_chain t N m (N-k) (by omega),show N-(N-k)=k by omega]⟩
      have e : z k ≠ z 0 := fun E => by have H:=z_inj E; omega
      rw [dist_comm]
      have D : dist (move t (z k)) (z k) ≤ h k := moved_dist t _ e
      exact D.trans ((small k (by omega)).le.trans (by linarith))
    · rw [move_fixed _ _ H,dist_self]
      positivity
lemma f_near (t : I) : ∀ ε : ℝ, 0 < ε → ∃ g : X ≃ₜ X, dist g.toContinuousMap (f t) < ε :=
  approximate t
end NearIso
