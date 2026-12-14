import GridTurns
import UpperChain

namespace OSP.HeilbronnRounding

theorem cross_neg_long {t v : ℝ} (ht : 0≤t) (hv : v≤4)
    (h1 : t+2<v) (h2 : v<t+4) :
    cross (onDiamond t) (onDiamond v)<0 := by
  have P := cross_pos_short (t:=t) (v:=v-2) ht (by linarith) (by linarith) (by linarith)
  have H := diamond_half_turn (t:=v-2) (by linarith) (by linarith)
  rw [show v-2+2=v by ring] at H
  rw [H]
  unfold cross at *
  simp
  linarith only [P]

theorem cross_swap (u v : ℝ×ℝ) : cross u v = -cross v u := by
  unfold cross
  ring

theorem grid_turn_sign {n : ℕ} [NeZero n] (i k : Fin n) (hk : 0<k.val) :
    ((2*k.val<n) → 0<cross (gridDir n i) (gridDir n (i+k))) ∧
    ((n≤2*k.val) → cross (gridDir n i) (gridDir n (i+k))≤0) ∧
    ((n<2*k.val) → cross (gridDir n i) (gridDir n (i+k))<0) := by
  let Δ : ℝ := 4/(n:ℝ)
  let t : ℝ := (i.val:ℝ)*Δ
  let d : ℝ := (k.val:ℝ)*Δ
  let v : ℝ := ((i+k).val:ℝ)*Δ
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : 0<Δ := by dsimp [Δ]; positivity
  have Hn : (n:ℝ)*Δ=4 := by dsimp [Δ]; field_simp
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht4 : t<4 := by
    rw [← Hn]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) hp
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hv4 : v<4 := by
    rw [← Hn]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (i+k).isLt) hp
  have hd0 : 0<d := mul_pos (by exact_mod_cast hk) hp
  have hd4 : d<4 := by
    rw [← Hn]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hp
  have dl (H : 2*k.val<n) : d<2 := by
    have K : 2*(k.val:ℝ)<(n:ℝ) := by exact_mod_cast H
    have J := mul_lt_mul_of_pos_right K hp
    rw [Hn] at J
    dsimp [d]; linarith only [J]
  have dg (H : n≤2*k.val) : 2≤d := by
    have K : (n:ℝ)≤2*(k.val:ℝ) := by exact_mod_cast H
    have J := mul_le_mul_of_nonneg_right K hp.le
    rw [Hn] at J
    dsimp [d]; linarith only [J]
  have dG (H : n<2*k.val) : 2<d := by
    have K : (n:ℝ)<2*(k.val:ℝ) := by exact_mod_cast H
    have J := mul_lt_mul_of_pos_right K hp
    rw [Hn] at J
    dsimp [d]; linarith only [J]
  change (_ → 0<cross (onDiamond t) (onDiamond v)) ∧
    (_ → cross (onDiamond t) (onDiamond v)≤0) ∧
    (_ → cross (onDiamond t) (onDiamond v)<0)
  have index : (i+k).val = (i.val+k.val)%n := rfl
  by_cases H : i.val+k.val<n
  · have E : v=t+d := by dsimp [v,t,d]; rw [index,Nat.mod_eq_of_lt H]; push_cast; ring
    refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩
    · exact cross_pos_short ht0 hv4.le (by linarith only [E,hd0]) (by linarith only [E,dl h])
    · exact cross_nonpos_long ht0 hv4.le (by linarith only [E,dg h])
    · exact cross_neg_long ht0 hv4.le (by linarith only [E,dG h]) (by linarith only [E,hd4])
  · have W : (i+k).val+n=i.val+k.val := by
      rw [index,Nat.mod_eq_sub_mod (le_of_not_gt H),Nat.mod_eq_of_lt (by have A := i.isLt; have B := k.isLt; omega)]
      omega
    have E : v+4=t+d := by
      rw [← Hn]
      have P : ((i+k).val:ℝ)+(n:ℝ)=(i.val:ℝ)+(k.val:ℝ) := by exact_mod_cast W
      dsimp [v,t,d]; linarith only [congrArg (fun x : ℝ => x*Δ) P]
    rw [cross_swap (onDiamond t) (onDiamond v)]
    refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩
    · exact neg_pos.mpr (cross_neg_long hv0 ht4.le (by linarith only [E,dl h])
        (by linarith only [E,hd0]))
    · rcases lt_or_eq_of_le (dg h) with h'|h'
      · exact neg_nonpos.mpr (cross_pos_short hv0 ht4.le (by linarith only [E,hd4])
          (by linarith only [E,h'])).le
      · have V : t=v+2 := by linarith only [E,h']
        have P := diamond_half_turn hv0 (t:=v) (by linarith only [V,ht4])
        rw [← V] at P
        rw [P]
        unfold cross
        simp
        nlinarith
    · exact neg_neg_of_pos (cross_pos_short hv0 ht4.le (by linarith only [E,hd4])
        (by linarith only [E,dG h]))

#print axioms grid_turn_sign
end OSP.HeilbronnRounding
