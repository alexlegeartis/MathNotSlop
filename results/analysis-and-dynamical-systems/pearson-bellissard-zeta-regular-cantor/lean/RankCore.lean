import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
open Set Filter Function
namespace PB
noncomputable section

abbrev Ray := ℕ → Bool
def bit (b : Bool) : ℕ := if b then 1 else 0
theorem bit_le (b : Bool) : bit b≤1 := by cases b <;> decide
def node (x : Ray) : ℕ→ℕ
  | 0 => 1
  | n+1 => 2*node x n+bit (x n)
@[simp] theorem node_zero (x : Ray) : node x 0=1 := rfl
@[simp] theorem node_succ (x : Ray) (n : ℕ) : node x (n+1)=2*node x n+bit (x n) := rfl
theorem node_ge_succ (x : Ray) (n : ℕ) : n+1≤node x n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [node_succ]; omega
theorem node_pos (x : Ray) (n : ℕ) : 0<node x n := (Nat.zero_lt_succ n).trans_le (node_ge_succ x n)
theorem node_lower (x : Ray) (n : ℕ) : 2^n≤node x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [node_succ,pow_succ]; omega
theorem node_upper (x : Ray) (n : ℕ) : node x n<2^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [node_succ,pow_succ]
    have h := bit_le (x n)
    omega
theorem node_parent (x : Ray) (n : ℕ) : node x (n+1)/2=node x n := by
  rw [node_succ]
  have h := bit_le (x n)
  omega
theorem node_drop (x : Ray) (n k : ℕ) : node x (n+k)/2^k=node x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_comm (2^k),←Nat.div_div_eq_div_mul,show n+(k+1)=n+k+1 by omega,node_parent,ih]
theorem node_strict (x : Ray) : StrictMono (node x) := strictMono_nat_of_lt_succ fun n => by
  rw [node_succ]; have h:=node_pos x n; omega

def Extends (u v : ℕ) : Prop := ∃ k : ℕ,v/2^k=u
def Cylinder (u : ℕ) : Set Ray := {x | ∃ n,node x n=u}
theorem extends_refl (u : ℕ) : Extends u u := ⟨0,by simp⟩
theorem extends_trans {u v w : ℕ} (h : Extends u v) (g : Extends v w) : Extends u w := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := g
  exact ⟨j+i,by rw [pow_add,←Nat.div_div_eq_div_mul,hj,hi]⟩
theorem extends_node {x : Ray} {i j : ℕ} (h : i≤j) : Extends (node x i) (node x j) := by
  refine ⟨j-i,?_⟩
  calc
    _ = node x (i+(j-i))/2^(j-i) := by rw [show i+(j-i)=j by omega]
    _ = _ := node_drop x i (j-i)
theorem extends_node_iff {x : Ray} {u j : ℕ} (hu : 0<u) :
    Extends u (node x j) ↔ ∃ i≤j,node x i=u := by
  constructor
  · rintro ⟨k,hk⟩
    have hkj : k≤j := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤k by omega)
      have hz := Nat.div_eq_of_lt ((node_upper x j).trans_le hh)
      rw [hz] at hk; omega
    refine ⟨j-k,by omega,?_⟩
    rw [show j=j-k+k by omega,node_drop] at hk
    exact hk
  · rintro ⟨i,hi,rfl⟩; exact extends_node hi

theorem mem_list_bound {h : List ℕ} {a : ℕ} (ha : a∈h) : a≤h.sum := List.le_sum_of_mem ha
theorem exists_unborn (h : List ℕ) : ∃ v : ℕ,0<v ∧ v∉h := by
  refine ⟨h.sum+1,by omega,fun hv=>?_⟩
  have hh:=mem_list_bound hv; omega
def leastMissing (h : List ℕ) : ℕ := Nat.find (exists_unborn h)
theorem leastMissing_spec (h : List ℕ) : 0<leastMissing h ∧ leastMissing h∉h := Nat.find_spec (exists_unborn h)
theorem below_missing_mem {h : List ℕ} {v : ℕ} (hv : 0<v) (hvl : v<leastMissing h) : v∈h := by
  by_contra hvn; exact Nat.find_min (exists_unborn h) hvl ⟨hv,hvn⟩

theorem exists_ray_miss (h : List ℕ) (x : Ray) : ∃ n,node x n∉h := by
  refine ⟨h.sum,fun hx=>?_⟩
  have hl:=node_ge_succ x h.sum
  have hh:=mem_list_bound hx
  omega
def missDepth (h : List ℕ) (x : Ray) : ℕ := Nat.find (exists_ray_miss h x)
def anchor (h : List ℕ) (x : Ray) : ℕ := node x (missDepth h x-1)
theorem missDepth_pos {h : List ℕ} (hh : 1∈h) (x : Ray) : 0<missDepth h x := by
  by_contra! h0
  have hz : missDepth h x=0 := by omega
  have hmiss := Nat.find_spec (exists_ray_miss h x)
  change node x (missDepth h x)∉_ at hmiss
  rw [hz,node_zero] at hmiss; exact hmiss hh
theorem anchor_mem {h : List ℕ} (hh : 1∈h) (x : Ray) : anchor h x∈h := by
  unfold anchor
  by_contra ht
  exact Nat.find_min (exists_ray_miss h x) (show missDepth h x-1<missDepth h x from by have := missDepth_pos hh x; omega) ht
theorem anchor_pos (h : List ℕ) (x : Ray) : 0<anchor h x := node_pos _ _

def zeros (u n : ℕ) : ℕ := u*2^n
theorem zeros_ge {u : ℕ} (hu : 0<u) (n : ℕ) : n+1≤zeros u n := by
  unfold zeros
  have h1 : n+1≤2^n := by induction n with | zero => decide | succ n ih => rw [pow_succ]; omega
  exact h1.trans (by simpa using Nat.mul_le_mul_right (2^n) (show 1≤u by omega))
theorem exists_zero_miss (h : List ℕ) {u : ℕ} (hu : 0<u) : ∃ n,zeros u n∉h := by
  refine ⟨h.sum,fun hv=>?_⟩
  have hf:=zeros_ge hu h.sum; have hh:=mem_list_bound hv; omega
def missZero (h : List ℕ) (u : ℕ) (hu : 0<u) : ℕ := Nat.find (exists_zero_miss h hu)
def fallback (h : List ℕ) (x : Ray) : ℕ := zeros (anchor h x) (missZero h _ (anchor_pos h x))
theorem missZero_pos {h : List ℕ} {u : ℕ} (hu : 0<u) (hm : u∈h) : 0<missZero h u hu := by
  by_contra! hz
  have he : missZero h u hu=0 := by omega
  have hh:=Nat.find_spec (exists_zero_miss h hu)
  change zeros u (missZero h u hu)∉h at hh
  rw [he] at hh
  exact hh (by simpa [zeros] using hm)
theorem zeros_succ (u n : ℕ) : zeros u (n+1)=2*zeros u n := by unfold zeros; rw [pow_succ]; ring
theorem fallback_spec {h : List ℕ} (hh : 1∈h) (x : Ray) :
    1<fallback h x ∧ fallback h x∉h ∧ (fallback h x)/2∈h ∧ fallback h x%2=0 := by
  let u:=anchor h x
  let k:=missZero h u (anchor_pos h x)
  have hk : 0<k := missZero_pos (anchor_pos h x) (anchor_mem hh x)
  have hkm : zeros u (k-1)∈h := by
    by_contra ht
    exact Nat.find_min (exists_zero_miss h (anchor_pos h x)) (show k-1<k by omega) ht
  have hnm : zeros u k∉h := Nat.find_spec (exists_zero_miss h (anchor_pos h x))
  have he : zeros u k=2*zeros u (k-1) := by rw [←zeros_succ,show k-1+1=k by omega]
  have hp := zeros_ge (anchor_pos h x) (k-1)
  change 1<zeros u k ∧ zeros u k∉h ∧ zeros u k/2∈h ∧ zeros u k%2=0
  have hp' : 0<zeros u (k-1) := (Nat.zero_lt_succ _).trans_le hp
  exact ⟨by rw [he]; omega,hnm,by rw [he]; simpa using hkm,by rw [he]; omega⟩

-- A sparse deterministic repair step at square lengths. Only a genuinely
-- eligible minimum missing vertex may be inserted; otherwise use fallback.
def Force (n : ℕ) : Prop := ∃ j : ℕ,j*j=n
def eligible (h : List ℕ) (v : ℕ) : Prop :=
  v%2=0 ∨ 2^(h.idxOf (v/2)+1)≤h.length+1
def choose (h : List ℕ) (x : Ray) : ℕ := by
  classical
  exact if Force h.length ∧ eligible h (leastMissing h) then leastMissing h else fallback h x

theorem choose_spec {h : List ℕ} (hh : 1∈h) (x : Ray) :
    1<choose h x ∧ choose h x∉h ∧ choose h x/2∈h ∧ eligible h (choose h x) := by
  unfold choose
  split_ifs with hc
  · have hm:=leastMissing_spec h
    have hlt : 1<leastMissing h := by
      by_contra! hle
      have he : leastMissing h=1 := by omega
      exact hm.2 (by simpa [he] using hh)
    exact ⟨hlt,hm.2,below_missing_mem (by omega) (by omega),hc.2⟩
  · have hf := fallback_spec hh x
    exact ⟨hf.1,hf.2.1,hf.2.2.1,Or.inl hf.2.2.2⟩
theorem choose_unforced {h : List ℕ} (x : Ray) (hn : ¬Force h.length) :
    choose h x=fallback h x := by simp [choose,hn]

def hist (x : ℕ→Ray) : ℕ→List ℕ
  | 0 => [1]
  | n+1 => hist x n ++ [choose (hist x n) (x (n+1))]
def enum (x : ℕ→Ray) : ℕ→ℕ
  | 0 => 1
  | n+1 => choose (hist x n) (x (n+1))
@[simp] theorem hist_zero (x : ℕ→Ray) : hist x 0=[1] := rfl
@[simp] theorem enum_zero (x : ℕ→Ray) : enum x 0=1 := rfl
theorem hist_succ (x : ℕ→Ray) (n : ℕ) : hist x (n+1)=hist x n++[enum x (n+1)] := rfl
@[simp] theorem hist_length (x : ℕ→Ray) (n : ℕ) : (hist x n).length=n+1 := by
  induction n with | zero => rfl | succ n ih => rw [hist_succ,List.length_append,ih]; rfl
theorem hist_root (x : ℕ→Ray) (n : ℕ) : 1∈hist x n := by
  induction n with | zero => simp | succ n ih => rw [hist_succ]; exact List.mem_append_left _ ih
theorem hist_prefix (x : ℕ→Ray) {n m : ℕ} (hnm : n≤m) : hist x n <+: hist x m := by
  induction m,hnm using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih => exact ih.trans ⟨[enum x (m+1)],(hist_succ x m).symm⟩
theorem hist_mem_mono (x : ℕ→Ray) {n m v : ℕ} (hnm : n≤m) (hv : v∈hist x n) : v∈hist x m :=
  (hist_prefix x hnm).subset hv
theorem enum_succ_spec (x : ℕ→Ray) (n : ℕ) :
    1<enum x (n+1) ∧ enum x (n+1)∉hist x n ∧ enum x (n+1)/2∈hist x n ∧
      eligible (hist x n) (enum x (n+1)) := choose_spec (hist_root x n) (x (n+1))
theorem enum_pos (x : ℕ→Ray) (n : ℕ) : 0<enum x n := by
  cases n with | zero => simp | succ n => have := (enum_succ_spec x n).1; omega
theorem hist_mem_iff (x : ℕ→Ray) (n v : ℕ) : v∈hist x n ↔ ∃ k≤n,enum x k=v := by
  induction n with
  | zero => simp [eq_comm]
  | succ n ih =>
    rw [hist_succ,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨k,hk,hkv⟩|rfl)
      · exact ⟨k,by omega,hkv⟩
      · exact ⟨n+1,le_rfl,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      by_cases h : k≤n
      · exact Or.inl ⟨k,h,rfl⟩
      · have : k=n+1 := by omega
        exact Or.inr (by rw [this])
theorem enum_injective (x : ℕ→Ray) : Injective (enum x) := by
  have h : ∀ i j : ℕ,i<j→enum x i≠enum x j := by
    intro i j hij he
    cases j with
    | zero => omega
    | succ j =>
      apply (enum_succ_spec x j).2.1
      exact (hist_mem_iff x j _).mpr ⟨i,by omega,he⟩
  intro i j he
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact False.elim (h i j hij he)
  · rfl
  · exact False.elim (h j i hji he.symm)

theorem enum_idxOf (x : ℕ→Ray) {k n : ℕ} (hkn : k≤n) :
    (hist x n).idxOf (enum x k)=k := by
  have hk : (hist x k).idxOf (enum x k)=k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [hist_succ,List.idxOf_append_of_notMem (enum_succ_spec x k).2.1]
      simp
  rw [←(hist_prefix x hkn).idxOf_eq_of_mem ((hist_mem_iff x k _).mpr ⟨k,le_rfl,rfl⟩)]
  exact hk

-- Fairness: the next minimum missing vertex eventually becomes eligible,
-- because its parent was already born. A sufficiently late square length
-- then forces its insertion; or it may already have been inserted.
theorem eventually_all_below (x : ℕ→Ray) (m : ℕ) :
    ∃ n,∀ v,0<v→v<m→v∈hist x n := by
  induction m with
  | zero => exact ⟨0,fun _ _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨n,hn⟩:=ih
    by_cases hm : m=0
    · exact ⟨n,fun v hv hl=>False.elim (by omega)⟩
    by_cases hmem : m∈hist x n
    · exact ⟨n,fun v hv hvm=>by rcases lt_or_eq_of_le (show v≤m from by omega) with h|rfl; exact hn v hv h; exact hmem⟩
    have hm1 : 1<m := by
      by_contra! h
      have he : m=1 := by omega
      exact hmem (by simpa [he] using hist_root x n)
    let L := (n+2^(n+2)+2)*(n+2^(n+2)+2)
    let N := L-1
    have hL : n+2≤L ∧ 2^(n+2)≤L := by
      have h := Nat.le_mul_self (n+2^(n+2)+2)
      change n+2^(n+2)+2≤L at h
      exact ⟨(Nat.add_le_add_right (Nat.le_add_right n (2^(n+2))) 2).trans h, (Nat.le_add_left (2^(n+2)) n).trans ((Nat.le_add_right _ 2).trans h)⟩
    have hnN : n≤N := Nat.le_sub_of_add_le (show n+1≤L from (show n+1≤n+2 by omega).trans hL.1)
    have hlen : (hist x N).length=L := by rw [hist_length]; unfold N; omega
    have hF : Force (hist x N).length := by rw [hlen]; exact ⟨n+2^(n+2)+2,rfl⟩
    have hsm : ∀ v,0<v→v<m→v∈hist x N := fun v hv hl=>hist_mem_mono x hnN (hn v hv hl)
    have hnew : m∈hist x (N+1) := by
      by_cases hdone : m∈hist x N
      · exact hist_mem_mono x (by omega) hdone
      have hleast : leastMissing (hist x N)=m := by
        apply le_antisymm (Nat.find_min' (exists_unborn (hist x N)) ⟨by omega,hdone⟩)
        by_contra! h
        have hh:=leastMissing_spec (hist x N)
        exact hh.2 (hsm _ hh.1 h)
      have hparent : m/2∈hist x n := hn _ (by omega) (by omega)
      have hi : (hist x N).idxOf (m/2)=(hist x n).idxOf (m/2) :=
        ((hist_prefix x hnN).idxOf_eq_of_mem hparent).symm
      have hib : (hist x n).idxOf (m/2)<n+1 := by rw [←hist_length x n]; exact List.idxOf_lt_length_of_mem hparent
      have he : eligible (hist x N) m := by
        right
        rw [hi,hlen]
        exact (Nat.pow_le_pow_right (by decide : 0<2) (show (hist x n).idxOf (m/2)+1≤n+2 by omega)).trans (by omega)
      have hc : enum x (N+1)=m := by
        change choose (hist x N) (x (N+1))=m
        have he' : eligible (hist x N) (leastMissing (hist x N)) := by rwa [hleast]
        rw [choose,if_pos ⟨hF,he'⟩,hleast]
      rw [hist_succ,hc]; simp
    refine ⟨N+1,fun v hv hvL=>?_⟩
    rcases lt_or_eq_of_le (show v≤m by omega) with h|rfl
    · exact hist_mem_mono x (by omega) (hsm v hv h)
    · exact hnew

theorem enum_surj_positive (x : ℕ→Ray) {v : ℕ} (hv : 0<v) : ∃ k,enum x k=v := by
  obtain ⟨n,hn⟩:=eventually_all_below x (v+1)
  obtain ⟨k,_,he⟩:=(hist_mem_iff x n v).mp (hn v hv (by omega))
  exact ⟨k,he⟩

abbrev Vertex := {v : ℕ // 0<v}
def enumeration (x : ℕ→Ray) : ℕ ≃ Vertex := Equiv.ofBijective
  (fun n=>⟨enum x n,enum_pos x n⟩)
  ⟨fun i j h=>enum_injective x (congrArg Subtype.val h),
    fun v=>by obtain ⟨k,hk⟩:=enum_surj_positive x v.property; exact ⟨k,Subtype.ext hk⟩⟩
def rank (x : ℕ→Ray) (v : Vertex) : ℕ := (enumeration x).symm v+1
theorem rank_pos (x : ℕ→Ray) (v : Vertex) : 0<rank x v := by unfold rank; omega
theorem rank_enum (x : ℕ→Ray) (n : ℕ) : rank x (enumeration x n)=n+1 := by simp [rank]
theorem enum_rank (x : ℕ→Ray) (v : Vertex) : enum x (rank x v-1)=v.val := by
  unfold rank
  have h : (enumeration x ((enumeration x).symm v)).val=v.val := by simp
  change enum x ((enumeration x).symm v)=v.val at h
  simpa only [Nat.add_sub_cancel] using h
theorem rank_root (x : ℕ→Ray) : rank x ⟨1,by decide⟩=1 := by
  have h : enumeration x 0=⟨1,by decide⟩ := rfl
  rw [←h,rank_enum]
def parent (v : Vertex) (hv : 1<v.val) : Vertex := ⟨v.val/2,by omega⟩
end
end PB
