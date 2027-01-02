import Grid
namespace Water
open Set Filter
open scoped Topology
noncomputable def r (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem r_pos (n : ℕ) : 0<r n := by unfold r; positivity
theorem r_step (n : ℕ) : r (n+1)=r n/2 := by rw [r,r,pow_succ]; ring
theorem r_inv (n : ℕ) : r n*(2:ℝ)^n=1 := by unfold r; rw [←mul_pow]; norm_num
theorem r_zero : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
noncomputable def idx (b : ℕ→Bool) (n : ℕ) (t : ℝ) : ℕ := ⌊(P b n:ℝ)*t⌋₊
noncomputable def val (b : ℕ→Bool) (n : ℕ) (t : ℝ) : ℝ := (node b n (idx b n t):ℝ)*r n
theorem idx_parent (b : ℕ→Bool) (n : ℕ) (t : ℝ) :
    idx b (n+1) t / M b n = idx b n t := by
  unfold idx
  rw [P,Nat.cast_mul,show (P b n:ℝ)*M b n*t=((P b n:ℝ)*t)*M b n by ring,
    Nat.mul_cast_floor_div_cancel (M_pos b n).ne']
theorem idx_lt (b : ℕ→Bool) (n : ℕ) {t : ℝ} (ht: t<1) : idx b n t<P b n := by
  by_cases h : 0≤t
  · have H := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h : 0≤(P b n:ℝ)*t)
    change (idx b n t:ℝ)≤_ at H
    exact_mod_cast H.trans_lt (by nlinarith [show 0<(P b n:ℝ) by exact_mod_cast P_pos b n] : (P b n:ℝ)*t<P b n)
  · rw [idx,Nat.floor_eq_zero.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) (P b n),le_of_not_ge h])]
    exact P_pos b n
theorem idx_grid (b : ℕ→Bool) (n i : ℕ) : idx b n ((i:ℝ)/P b n)=i := by
  have hp : (P b n:ℝ)≠0 := by exact_mod_cast (P_pos b n).ne'
  rw [idx,show (P b n:ℝ)*((i:ℝ)/P b n)=i by field_simp [hp],Nat.floor_natCast]
theorem idx_le (b : ℕ→Bool) (n : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : idx b n t≤P b n := by
  have H := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (P b n)) ht.1)
  have hh : (P b n:ℝ)*t≤P b n := by simpa using mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (P b n))
  exact_mod_cast H.trans hh
theorem val_range (b : ℕ→Bool) (n : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : val b n t∈Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (r_pos n).le,?_⟩
  have h := node_bounds b n (idx b n t) (idx_le b n ht)
  have h' : (node b n (idx b n t):ℝ)≤(2:ℝ)^n := by exact_mod_cast h
  have H := mul_le_mul_of_nonneg_right h' (r_pos n).le
  rw [mul_comm ((2:ℝ)^n) (r n),r_inv] at H
  exact H
theorem val_grid (b : ℕ→Bool) (n i : ℕ) : val b n ((i:ℝ)/P b n)=(node b n i:ℝ)*r n := by
  rw [val,idx_grid]
theorem grid_refine (b : ℕ→Bool) (n i : ℕ) : ((i:ℝ)/P b n)=((i*M b n:ℕ):ℝ)/P b (n+1) := by
  rw [P,Nat.cast_mul,Nat.cast_mul]
  have h : (M b n:ℝ)≠0 := by exact_mod_cast (M_pos b n).ne'
  rw [mul_div_mul_right _ _ h]
theorem val_fixed (b : ℕ→Bool) (n i : ℕ) :
    val b (n+1) ((i:ℝ)/P b n)=val b n ((i:ℝ)/P b n) := by
  rw [grid_refine b n i,val_grid, fixed_node,←grid_refine b n i,val_grid,r_step]
  push_cast; ring
theorem val_step (b : ℕ→Bool) (n : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    |val b (n+1) t-val b n t|≤r n := by
  rcases ht.2.lt_or_eq with ht'|rfl
  · let i:=idx b n t
    let j:=idx b (n+1) t%M b n
    have hj : j<M b n := Nat.mod_lt _ (M_pos b n)
    have hi : i<P b n := idx_lt b n ht'
    have hE : idx b (n+1) t=i*M b n+j := by
      dsimp [i,j]
      rw [←idx_parent b n t]; exact (Nat.div_add_mod' _ _).symm
    have H := walk_loc (M_cases b n) (adj b n i hi) hj.le
    have A : (2*min (node b n i) (node b n (i+1)):ℕ)≤walk (M b n) (node b n i) (node b n (i+1)) j := H.1
    have A' : (2*min (node b n i) (node b n (i+1)):ℝ)≤(walk (M b n) (node b n i) (node b n (i+1)) j:ℝ) := by exact_mod_cast A
    have B' : (walk (M b n) (node b n i) (node b n (i+1)) j:ℝ)≤2*min (node b n i) (node b n (i+1))+2 := by exact_mod_cast H.2
    have hnN : node b n i≤min (node b n i) (node b n (i+1))+1 := by
      rcases adj b n i hi with h|h
      · rw [min_eq_left (by omega)]; omega
      · rw [min_eq_right (by omega)]; omega
    have hn : (node b n i:ℝ)≤((min (node b n i) (node b n (i+1)):ℕ):ℝ)+1 := by exact_mod_cast hnN
    have hm : ((min (node b n i) (node b n (i+1)):ℕ):ℝ)≤node b n i := by exact_mod_cast min_le_left _ _
    unfold val
    rw [hE,child_node b n i j hj.le,r_step]
    change |(walk (M b n) (node b n i) (node b n (i+1)) j:ℝ)*(r n/2)-(node b n i:ℝ)*r n|≤r n
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right A' (r_pos n).le,mul_le_mul_of_nonneg_right hn (r_pos n).le]
    · nlinarith [mul_le_mul_of_nonneg_right B' (r_pos n).le,mul_le_mul_of_nonneg_right hm (r_pos n).le]
  · have he : ((P b n:ℕ):ℝ)/P b n=1 := div_self (by exact_mod_cast (P_pos b n).ne')
    rw [←he,val_fixed,sub_self,abs_zero]; exact (r_pos n).le
theorem val_gap (b : ℕ→Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {n m : ℕ} (hm : n≤m) :
    |val b m t-val b n t|≤2*r n-2*r m := by
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ m hm ih=>
    rw [r_step]
    have H := abs_add_le (val b (m+1) t-val b m t) (val b m t-val b n t)
    rw [show val b (m+1) t-val b m t+(val b m t-val b n t)=val b (m+1) t-val b n t by ring] at H
    linarith [val_step b m ht]
theorem val_cauchy (b : ℕ→Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : CauchySeq (fun n=>val b n t) := by
  apply cauchySeq_of_dist_le_of_summable r
  · intro n; rw [Real.dist_eq,abs_sub_comm]; exact val_step b n ht
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
noncomputable def path (b : ℕ→Bool) (t : ℝ) : ℝ :=
  if ht:t∈Icc (0:ℝ) 1 then Classical.choose (cauchySeq_tendsto_of_complete (val_cauchy b ht)) else 0
theorem path_limit (b : ℕ→Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun n=>val b n t) atTop (𝓝 (path b t)) := by
  rw [path,dif_pos ht]; exact Classical.choose_spec (cauchySeq_tendsto_of_complete (val_cauchy b ht))
theorem path_range (b : ℕ→Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : path b t∈Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (path_limit b ht) (Eventually.of_forall (fun n=>val_range b n ht))
theorem path_error (b : ℕ→Bool) (n : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    |path b t-val b n t|≤2*r n := by
  apply le_of_tendsto ((path_limit b ht).sub tendsto_const_nhds).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (val_gap b ht hm).trans (by linarith [r_pos m])
theorem grid_mem (b : ℕ→Bool) (n i : ℕ) (hi : i≤P b n) : ((i:ℝ)/P b n)∈Icc (0:ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by exact_mod_cast P_pos b n)).mpr (by exact_mod_cast hi)⟩
theorem path_grid (b : ℕ→Bool) (n i : ℕ) (hi : i≤P b n) :
    path b ((i:ℝ)/P b n)=(node b n i:ℝ)*r n := by
  let t:=(i:ℝ)/P b n
  have aux : ∀ m≥n, ∃ j : ℕ, t=(j:ℝ)/P b m ∧ val b m t=val b n t := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>exact ⟨i,rfl,rfl⟩
    | succ m hm ih=>
      obtain ⟨j,hj,H⟩:=ih
      exact ⟨j*M b m,hj.trans (grid_refine b m j),by rw [hj,val_fixed,←hj,H]⟩
  have ht:=grid_mem b n i hi
  have H : ∀ᶠ m in atTop, val b m t=val b n t :=
    (eventually_ge_atTop n).mono (fun m hm=>(aux m hm).choose_spec.2)
  have He := tendsto_nhds_unique (path_limit b ht) (tendsto_const_nhds.congr' (H.mono (fun _ h=>h.symm)))
  exact He.trans (val_grid b n i)
theorem idx_close (b : ℕ→Bool) (n : ℕ) {s t : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (hst : s≤t) (hd : t-s≤1/(P b n:ℝ)) :
    idx b n s≤ idx b n t ∧ idx b n t≤ idx b n s+1 := by
  have hp : 0<(P b n:ℝ) := by exact_mod_cast P_pos b n
  have h1 : idx b n s≤ idx b n t := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hp.le)
  have h2 := Nat.floor_le (mul_nonneg hp.le ht.1)
  have h3 := Nat.lt_floor_add_one ((P b n:ℝ)*s)
  have hd' := (le_div_iff₀ hp).mp hd
  have h4 : (idx b n t:ℝ)<(idx b n s:ℝ)+2 := by unfold idx; nlinarith
  have h5 : idx b n t < idx b n s+2 := by exact_mod_cast h4
  exact ⟨h1, by omega⟩
theorem val_close (b : ℕ→Bool) (n : ℕ) {s t : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (hst : s≤t) (hd : t-s≤1/(P b n:ℝ)) :
    |val b n t-val b n s|≤r n := by
  obtain ⟨h1,h2⟩:=idx_close b n hs ht hst hd
  by_cases h : idx b n s=idx b n t
  · simp [val,h,(r_pos n).le]
  have H : idx b n t=idx b n s+1 := by omega
  have hL:=idx_le b n ht
  have hi : idx b n s<P b n := by omega
  have hA:=adj b n (idx b n s) hi
  unfold val
  rw [H,←sub_mul,abs_mul,abs_of_pos (r_pos n)]
  have he : |(node b n (idx b n s+1):ℝ)-node b n (idx b n s)|=1 := by
    rcases hA with hA|hA
    · rw [hA,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]
    · rw [hA,Nat.cast_add,Nat.cast_one,show (node b n (idx b n s+1):ℝ)-
        ((node b n (idx b n s+1):ℝ)+1)= -1 by ring]; norm_num
  rw [he,one_mul]
theorem path_close (b : ℕ→Bool) (n : ℕ) {s t : ℝ} (hs : s∈Icc (0:ℝ) 1)
    (ht : t∈Icc (0:ℝ) 1) (hst : s≤t) (hd : t-s≤1/(P b n:ℝ)) :
    |path b t-path b s|≤5*r n := by
  have hA := path_error b n ht
  have hB := path_error b n hs
  have hC := val_close b n hs ht hst hd
  rw [show path b t-path b s=(path b t-val b n t)+(val b n t-val b n s)+(val b n s-path b s) by ring]
  exact (abs_add_le ..).trans (by
    have H:=abs_add_le (path b t-val b n t) (val b n t-val b n s)
    have HB : |val b n s-path b s|≤2*r n := by rw [abs_sub_comm]; exact hB
    linarith)
theorem path_cont (b : ℕ→Bool) : ContinuousOn (path b) (Icc (0:ℝ) 1) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  have H : ∀ᶠ n in atTop, r n<ε/5 := r_zero.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n,hn⟩:=H.exists
  refine ⟨1/(P b n:ℝ),one_div_pos.mpr (by exact_mod_cast P_pos b n),?_⟩
  intro s hs hst
  rw [Real.dist_eq] at hst ⊢
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] at hst
    rw [abs_sub_comm]; exact (path_close b n hs ht h hst.le).trans_lt (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
    exact (path_close b n ht hs h hst.le).trans_lt (by linarith)
end Water
