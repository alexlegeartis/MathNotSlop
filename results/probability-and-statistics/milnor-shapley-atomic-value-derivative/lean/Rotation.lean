import Density
import Mathlib.Logic.Relation

namespace MS
open Set Filter
open scoped Topology
noncomputable section

def period (P : Param) := 1+P.a
theorem period_pos (P : Param) : 0<period P := by unfold period; linarith [P.a_pos]
theorem period_lt (P : Param) : period P<P.R := P.L_lt
theorem period_irr (P : Param) : Irrational (1/period P) := by
  rw [one_div]
  apply Irrational.inv
  unfold period
  simpa using P.irr.natCast_add 1

def ShiftStep (P : Param) (x y : ℝ) : Prop :=
  Interior P x ∧ Interior P y ∧ (y=x+1 ∨ y=x-P.a)
abbrev Reach (P : Param) := Relation.ReflTransGen (ShiftStep P)

theorem reach_add (P : Param) (x : ℝ) (N : ℕ) (hx : Interior P x) (hN : x+N<P.R) :
    Reach P x (x+N) := by
  induction N with
  | zero => simpa using (Relation.ReflTransGen.refl : Reach P x x)
  | succ N ih =>
    have hN' : x+(N:ℝ)<P.R := by push_cast at hN; linarith
    have hu : Interior P (x+N) := ⟨by linarith [hx.1,Nat.cast_nonneg (α:=ℝ) N],hN'⟩
    have hn0 : 0<x+(N+1:ℕ) := by push_cast; linarith [hx.1,Nat.cast_nonneg (α:=ℝ) N]
    exact (ih hN').tail ⟨hu,⟨hn0,hN⟩,Or.inl (by push_cast; ring)⟩

theorem reach_sub (P : Param) (x : ℝ) (N : ℕ) (hx : Interior P x) (hN : 0<x-N*P.a) :
    Reach P x (x-N*P.a) := by
  induction N with
  | zero => simpa using (Relation.ReflTransGen.refl : Reach P x x)
  | succ N ih =>
    have hN' : 0<x-(N:ℝ)*P.a := by push_cast at hN; linarith [P.a_pos]
    have hn : 0≤(N:ℝ)*P.a := mul_nonneg (Nat.cast_nonneg _) P.a_pos.le
    have hu : Interior P (x-N*P.a) := ⟨hN',by linarith [hx.2]⟩
    have hv : Interior P (x-(N+1:ℕ)*P.a) := ⟨hN,by push_cast; linarith [hx.2,P.a_pos]⟩
    exact (ih hN').tail ⟨hu,hv,Or.inr (by push_cast; ring)⟩

/-- Enter any interval of length 1+a strictly within (0,R). The first run
of +1 or -a is chosen by its minimal crossing time. -/
theorem enter_interval (P : Param) (l x : ℝ) (hl : 0<l) (hu : l+period P<P.R)
    (hx : Interior P x) :
    ∃ z ∈ Ico l (l+period P), Reach P x z := by
  by_cases hxl : x<l
  · have H : ∃ n : ℕ, l≤x+n := by
      obtain ⟨n,hn⟩ := exists_nat_gt (l-x)
      exact ⟨n,by linarith⟩
    let N := Nat.find H
    have hN : l≤x+N := Nat.find_spec H
    have hnpos : 0<N := by
      by_contra hn
      have he : N=0 := by omega
      rw [he,Nat.cast_zero,add_zero] at hN
      exact (not_le_of_gt hxl) hN
    have hprev : ¬ l≤x+(N-1:ℕ) := Nat.find_min H (by omega)
    have hN' : x+N<l+1 := by
      push_cast [Nat.cast_sub (show 1≤N by omega)] at hprev
      linarith
    have hz : x+N<l+period P := by unfold period; linarith [P.a_pos]
    exact ⟨x+N,⟨hN,hz⟩,reach_add P x N hx (hz.trans hu)⟩
  · by_cases hxu : x<l+period P
    · exact ⟨x,⟨le_of_not_gt hxl,hxu⟩,Relation.ReflTransGen.refl⟩
    · have H : ∃ n : ℕ, x-n*P.a < l+period P := by
        obtain ⟨n,hn⟩ := exists_nat_gt ((x-(l+period P))/P.a)
        have h := (div_lt_iff₀ P.a_pos).mp hn
        exact ⟨n,by linarith⟩
      let N := Nat.find H
      have hN : x-N*P.a<l+period P := Nat.find_spec H
      have hnpos : 0<N := by
        by_contra hn
        have he : N=0 := by omega
        rw [he,Nat.cast_zero,zero_mul,sub_zero] at hN
        exact hxu hN
      have hprev : ¬ x-(N-1:ℕ)*P.a<l+period P := Nat.find_min H (by omega)
      have hz : l≤x-N*P.a := by
        push_cast [Nat.cast_sub (show 1≤N by omega)] at hprev
        unfold period at hprev
        linarith
      exact ⟨x-N*P.a,⟨hz,hN⟩,reach_sub P x N hx (hl.trans_le hz)⟩

def rotate (P : Param) (l x : ℝ) : ℝ :=
  if x+1<l+period P then x+1 else x-P.a

theorem rotate_mem (P : Param) (l x : ℝ) (hx : x∈Ico l (l+period P)) :
    rotate P l x ∈ Ico l (l+period P) := by
  unfold rotate
  split_ifs with h
  · exact ⟨by linarith [hx.1],h⟩
  · unfold period at h hx ⊢
    exact ⟨by linarith,by linarith [hx.2,P.a_pos]⟩

theorem rotate_step (P : Param) (l x : ℝ) (hl : 0<l) (hu : l+period P<P.R)
    (hx : x∈Ico l (l+period P)) : ShiftStep P x (rotate P l x) := by
  have hr := rotate_mem P l x hx
  refine ⟨⟨hl.trans_le hx.1,hx.2.trans hu⟩,⟨hl.trans_le hr.1,hr.2.trans hu⟩,?_⟩
  unfold rotate
  split_ifs <;> simp

theorem rotate_coe (P : Param) (l x : ℝ) :
    (rotate P l x : AddCircle (period P)) =
      (x : AddCircle (period P))+(1:ℝ) := by
  rw [← AddCircle.coe_add]
  unfold rotate
  split_ifs with h
  · rfl
  · have he : x-P.a+period P=x+1 := by unfold period; ring
    rw [← he,AddCircle.coe_add_period]

def spin (P : Param) (l z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => rotate P l (spin P l z n)

theorem spin_mem (P : Param) (l z : ℝ) (hz : z∈Ico l (l+period P)) (n : ℕ) :
    spin P l z n∈Ico l (l+period P) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact rotate_mem P l _ ih

theorem spin_reach (P : Param) (l z : ℝ) (hl : 0<l) (hu : l+period P<P.R)
    (hz : z∈Ico l (l+period P)) (n : ℕ) : Reach P z (spin P l z n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail (rotate_step P l _ hl hu (spin_mem P l z hz n))

theorem spin_coe (P : Param) (l z : ℝ) (n : ℕ) :
    (spin P l z n : AddCircle (period P)) = (z : AddCircle (period P)) + n • (1:ℝ) := by
  induction n with
  | zero => simp [spin]
  | succ n ih =>
    change (rotate P l (spin P l z n) : AddCircle (period P)) = _
    rw [rotate_coe,ih,succ_nsmul]
    rw [add_assoc]

/-- Every nonempty open subinterval of the rotation interval is reached. -/
theorem rotation_hit (P : Param) (l z c d : ℝ)
    (hz : z∈Ico l (l+period P)) (hc : l≤c) (hd : d≤l+period P) (hcd : c<d) :
    ∃ n, spin P l z n ∈ Ioo c d := by
  let L := period P
  letI : Fact (0<L) := ⟨period_pos P⟩
  have hdense : DenseRange (fun n : ℕ => n • ((1:ℝ) : AddCircle L)) :=
    dense_nonnegative_circle (period_irr P)
  let U : Set (AddCircle L) := ((↑) : ℝ→AddCircle L) '' Ioo c d
  have ho : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let V := (fun y : AddCircle L => (z:AddCircle L)+y) ⁻¹' U
  have hv : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  obtain ⟨r,hr⟩ := nonempty_Ioo.mpr hcd
  have hV : V.Nonempty := by
    refine ⟨(r:AddCircle L)-(z:AddCircle L),?_⟩
    change (z:AddCircle L)+((r:AddCircle L)-(z:AddCircle L))∈U
    rw [add_comm,sub_add_cancel]
    exact ⟨r,hr,rfl⟩
  obtain ⟨n,hn⟩ := hdense.exists_mem_open hv hV
  change (z:AddCircle L)+n • ((1:ℝ):AddCircle L)∈U at hn
  obtain ⟨u,hu,he⟩ := hn
  have hspin := spin_mem P l z hz n
  have hcoe := spin_coe P l z n
  have hu' : u∈Ico l (l+L) := ⟨hc.trans hu.1.le,hu.2.trans_le hd⟩
  have eq : spin P l z n=u := (AddCircle.coe_eq_coe_iff_of_mem_Ico hspin hu').mp (hcoe.trans he.symm)
  exact ⟨n,eq ▸ hu⟩

theorem reach_near_top (P : Param) (x h : ℝ) (hx : Interior P x) (hh : 0<h) :
    ∃ z, Reach P x z ∧ Interior P z ∧ P.R-h<z := by
  let l := (max 0 (P.R-h-period P) + (P.R-period P))/2
  have hmax : max 0 (P.R-h-period P) < P.R-period P :=
    max_lt (by linarith [period_lt P]) (by linarith)
  have hl : 0<l := by dsimp [l]; linarith [le_max_left 0 (P.R-h-period P),period_lt P]
  have hu : l+period P<P.R := by dsimp [l]; linarith
  have hlow : P.R-h<l+period P := by dsimp [l]; linarith [le_max_right 0 (P.R-h-period P)]
  obtain ⟨t,ht,hr⟩ := enter_interval P l x hl hu hx
  obtain ⟨n,hn⟩ := rotation_hit P l t (max l (P.R-h)) (l+period P) ht
    (le_max_left _ _) le_rfl (max_lt (by linarith [period_pos P]) hlow)
  refine ⟨spin P l t n, hr.trans (spin_reach P l t hl hu ht n), ?_,?_⟩
  · exact ⟨hl.trans_le ((le_max_left _ _).trans hn.1.le),hn.2.trans hu⟩
  · exact (le_max_right _ _).trans_lt hn.1

theorem equality_along_reach (P : Param) {x z h : ℝ} (hh : 0<h)
    (hr : Reach P x z) (hx : Interior P x) (he : w P x=w P (x+h)) :
    Interior P (z+h) ∧ w P z=w P (z+h) := by
  induction hr with
  | refl =>
    have hi := w_interior_strict P hx
    exact ⟨w_between_implies_interior P (he ▸ hi.1) (he ▸ hi.2),he⟩
  | @tail y z hr hs ih =>
    obtain ⟨hy,hz,hshift⟩ := hs
    have HP := plateau_propagate P hy ih.1 (by linarith) ih.2
    have H : w P z=w P (z+h) := by
      rcases hshift with rfl|rfl
      · convert HP.1 using 2; ring
      · convert HP.2.2 using 2; ring
    have hi := w_interior_strict P hz
    exact ⟨w_between_implies_interior P (H ▸ hi.1) (H ▸ hi.2),H⟩

theorem strict_increase (P : Param) : StrictMonoOn (w P) (Ioo 0 P.R) := by
  intro x hx y hy hxy
  have hxy' := (w_profile P).mono hxy.le
  by_contra hn
  have he : w P x=w P y := le_antisymm hxy' (le_of_not_gt hn)
  let h := y-x
  have hh : 0<h := sub_pos.mpr hxy
  have he' : w P x=w P (x+h) := by convert he using 2; unfold h; ring
  obtain ⟨z,hr,hz,hzt⟩ := reach_near_top P x h hx hh
  have hz' := (equality_along_reach P hh hr hx he').1
  linarith [hz'.2]

end
end MS
