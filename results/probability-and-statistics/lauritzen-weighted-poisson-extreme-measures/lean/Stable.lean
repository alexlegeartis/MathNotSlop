import Fiber
open Finset
namespace Lauritzen

lemma stat_positive_lower (h:ℕ) (x:List ℕ) (hp:0<stat h x) : h+1≤stat h x := by
  induction x generalizing h with
  | nil => simp [stat] at hp
  | cons a x ih =>
    rw [stat] at hp ⊢
    by_cases ha:a=0
    · subst a; simp at hp ⊢; have H:=ih (h+1) hp; omega
    · have H : h+1≤(h+1)*a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha)
      omega
lemma stat_zero_eq {h:ℕ} {x:List ℕ} (he:stat h x=0) : x=List.replicate x.length 0 := by
  induction x generalizing h with
  | nil => rfl
  | cons a x ih =>
    rw [stat] at he
    have H : (h+1)*a=0 := by omega
    have Ha : a=0 := (Nat.mul_eq_zero.mp H).resolve_left (by omega)
    have Hx : stat (h+1) x=0 := by omega
    subst a
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons 0) (ih Hx)

lemma fiber_pad {h n t e:ℕ} (ht:t≤h+n) :
    fiber h (n+e) t=(fiber h n t).image (fun x=>x++List.replicate e 0) := by
  ext z; rw [mem_fiber,mem_image]
  constructor
  · rintro ⟨hl,hs⟩
    let x := z.take n
    let y := z.drop n
    have he : x++y=z := List.take_append_drop _ _
    have hx : x.length=n := by simp [x,hl]
    have hy : y.length=e := by simp [y,hl]
    have H := congrArg (stat h) he
    rw [stat_append,hx,hs] at H
    have hzero : stat (h+n) y=0 := by
      by_contra hn
      have HH := stat_positive_lower (h+n) y (Nat.pos_of_ne_zero hn)
      omega
    have hyz := stat_zero_eq hzero
    rw [hy] at hyz
    exact ⟨x,(mem_fiber _ _ _ _).mpr ⟨hx,by omega⟩,by rw [←hyz,he]⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hl,hs⟩:= (mem_fiber _ _ _ _).mp hx
    rw [List.length_append,hl,List.length_replicate,stat_append,stat_replicate_zero,hs,add_zero]
    exact ⟨rfl,rfl⟩
lemma coeff_pad {h n t e:ℕ} (ht:t≤h+n) : coeff h (n+e) t=coeff h n t := by
  unfold coeff; rw [fiber_pad ht,sum_image]
  · simp [weight_append,weight_rep_zero]
  · intro a _ b _ he; exact (List.append_left_inj _).mp he
lemma kernel_stable {m n t:ℕ} (hm:0<m) (ht:t≤m) (hmn:m≤n) {x:List ℕ} (hx:x.length≤m) :
    kernel n t x=kernel m t x := by
  by_cases hs:stat 0 x≤t
  · rw [kernel_factor (hx.trans hmn) hs,kernel_factor hx hs]
    rw [show n-x.length=(m-x.length)+(n-m) by omega,coeff_pad (show t-stat 0 x≤x.length+(m-x.length) by omega)]
    rw [show n=m+(n-m) by omega,coeff_pad (show t≤0+m by omega)]
  · rw [kernel_stat_zero (by omega : t<stat 0 x),kernel_stat_zero (by omega : t<stat 0 x)]

end Lauritzen
