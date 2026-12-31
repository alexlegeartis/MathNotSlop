import Finite
open scoped BigOperators
open Finset Function
namespace Janson
noncomputable section

def atW (w : ℕ→ℝ) (n M s : ℕ) (i : Fin n) (k : Fin (M+1)) : ℝ :=
  ∑ x ∈ (rows n M s).filter (fun x => x i=k), wt w x

theorem atW_remove {n M s : ℕ} (i : Fin n) (k : Fin (M+1)) (hks : k.val≤s)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) :
    atW w n M s i k*w 0 ≤ Z w n M (s-k.val)*w k.val := by
  let S := (rows n M s).filter (fun x => x i=k)
  let f : Row n M → Row n M := fun x => update x i 0
  have inj : Set.InjOn f (↑S : Set (Row n M)) := by
    intro x hx y hy h
    have hx' : x i=k := (mem_filter.mp hx).2
    have hy' : y i=k := (mem_filter.mp hy).2
    funext j
    by_cases hj : j=i
    · simp [hj,hx',hy']
    · simpa [f,update_of_ne hj] using congrFun h j
  have incl : S.image f ⊆ rows n M (s-k.val) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have ht : total y=s := (mem_filter.mp (mem_filter.mp hy).1).2
    have hk : y i=k := (mem_filter.mp hy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have H := total_update y i (0 : Fin (M+1))
    rw [ht,hk] at H
    change total (f y)+k.val=s+0 at H
    omega
  have H (x : Row n M) (hx : x∈S) : wt w x*w 0 = wt w (f x)*w k.val := by
    have hk := (mem_filter.mp hx).2
    have E := wt_update w x i (0 : Fin (M+1))
    rw [hk] at E
    exact E.symm
  unfold atW Z
  rw [sum_mul,sum_mul]
  change ∑ x∈S, wt w x*w 0 ≤ _
  calc
    _ = ∑ x∈S, wt w (f x)*w k.val := sum_congr rfl H
    _ = ∑ x∈S.image f, wt w x*w k.val := (sum_image (f := fun x : Row n M => wt w x*w k.val) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => mul_nonneg (wt_nonneg w hw x) (hw _))

theorem atW_zeroWeight {n M s : ℕ} (w : ℕ→ℝ) (i : Fin n) (k : Fin (M+1))
    (h : w k.val=0) : atW w n M s i k=0 := by
  unfold atW
  apply sum_eq_zero
  intro x hx
  have H := (mem_filter.mp hx).2
  unfold wt
  rw [← prod_erase_mul _ _ (mem_univ i),H,h,mul_zero]

theorem atW_above {n M s : ℕ} (w : ℕ→ℝ) (i : Fin n) (k : Fin (M+1))
    (h : s<k.val) : atW w n M s i k=0 := by
  unfold atW
  apply sum_eq_zero
  intro x hx
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  have hs := (mem_filter.mp hx).2
  have H : (x i).val≤total x := by
    unfold total
    exact Finset.single_le_sum (f := fun j : Fin n => (x j).val) (by intro j hj; exact Nat.zero_le _) (mem_univ i)
  rw [hk,hs] at H
  omega

theorem step_bound {n M s a : ℕ} (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (hn : M<n)
    (ha : 0<a) (hpa : 0<w a) (hs : s+a≤M) {b : ℝ}
    (hb : (M:ℝ)*w 0 ≤ b*((n:ℝ)-(M:ℝ))*w a) :
    Z w n M s ≤ b*Z w n M (s+a) := by
  let af : Fin (M+1) := ⟨a,by omega⟩
  have haf : af≠0 := by intro hf; have E := congrArg Fin.val hf; exact ha.ne' E
  have H := recurrence (n:=n) (s:=s) af haf w hw hs
  change ((n:ℝ)-(M:ℝ))*Z w n M s*w a ≤ (M:ℝ)*Z w n M (s+a)*w 0 at H
  have hp : (0:ℝ)<(n:ℝ)-(M:ℝ) := sub_pos.mpr (by exact_mod_cast hn)
  have E := mul_le_mul_of_nonneg_right hb (Z_nonneg w hw n M (s+a))
  apply (mul_le_mul_iff_right₀ (mul_pos hp hpa)).mp
  calc
    (((n:ℝ)-(M:ℝ))*w a) * Z w n M s = ((n:ℝ)-(M:ℝ))*Z w n M s*w a := by ring
    _ ≤ (M:ℝ)*Z w n M (s+a)*w 0 := H
    _ = ((M:ℝ)*w 0)*Z w n M (s+a) := by ring
    _ ≤ b*((n:ℝ)-(M:ℝ))*w a*Z w n M (s+a) := E
    _ = (((n:ℝ)-(M:ℝ))*w a)*(b*Z w n M (s+a)) := by ring

theorem repeat_step {n M s d q : ℕ} (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (hn : M<n)
    (hd : 0<d) (hpd : 0<w d) (hs : s+d*q≤M) {b : ℝ} (hb0 : 0≤b)
    (hb : (M:ℝ)*w 0 ≤ b*((n:ℝ)-(M:ℝ))*w d) :
    Z w n M s ≤ b^q*Z w n M (s+d*q) := by
  induction q generalizing s with
  | zero => simp
  | succ q ih =>
    have H : s+d≤M := by rw [Nat.mul_succ] at hs; omega
    have H' : (s+d)+d*q≤M := by rw [Nat.mul_succ] at hs; omega
    calc
      _ ≤ b*Z w n M (s+d) := step_bound w hw hn hd hpd H hb
      _ ≤ b*(b^q*Z w n M ((s+d)+d*q)) := mul_le_mul_of_nonneg_left (ih H') hb0
      _ = _ := by rw [Nat.mul_succ]; rw [show s+d+d*q=s+(d*q+d) by omega]; ring

/-- Choose one legal representative of each residue class, using zero if that
    class never occurs in the support. No span-normalization is required. -/
def representative (w : ℕ→ℝ) (d : ℕ) (r : Fin d) : ℕ := by
  classical
  exact if h : ∃ a : ℕ, 0<w a ∧ a%d=r.val then Nat.find h else 0

theorem rep_pos (w : ℕ→ℝ) (d : ℕ) (r : Fin d) (h0 : 0<w 0) : 0<w (representative w d r) := by
  classical
  unfold representative
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact h0

theorem rep_decomposition (w : ℕ→ℝ) (d k : ℕ) (hd : 0<d) (hk : 0<w k) :
    ∃ r : Fin d, ∃ q : ℕ, k=representative w d r+d*q := by
  classical
  let r : Fin d := ⟨k%d,Nat.mod_lt _ hd⟩
  have he : ∃ a : ℕ, 0<w a∧a%d=r.val := ⟨k,hk,rfl⟩
  have hrep : representative w d r=Nat.find he := by simp [representative,he]
  have hle : representative w d r≤k := by rw [hrep]; exact Nat.find_min' he ⟨hk,rfl⟩
  have hm : representative w d r%d=k%d := by rw [hrep]; exact (Nat.find_spec he).2
  let a := representative w d r
  have hdle : a/d≤k/d := Nat.div_le_div_right hle
  refine ⟨r,k/d-a/d,?_⟩
  have H1 := Nat.mod_add_div k d
  have H2 := Nat.mod_add_div a d
  change a%d=k%d at hm
  rw [hm] at H2
  rw [Nat.mul_sub]
  have H3 : d*(a/d)≤d*(k/d) := Nat.mul_le_mul_left d hdle
  omega

def repBound (w : ℕ→ℝ) (d : ℕ) : ℕ := ∑ r : Fin d, representative w d r

theorem rep_le (w : ℕ→ℝ) (d : ℕ) (r : Fin d) : representative w d r≤repBound w d :=
  Finset.single_le_sum (f := representative w d) (by intro i hi; exact Nat.zero_le _) (mem_univ r)
end
end Janson

