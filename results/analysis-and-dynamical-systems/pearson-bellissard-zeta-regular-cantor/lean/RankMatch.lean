import RankCore
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
open Set Filter Function
open scoped BigOperators Topology
namespace PB
noncomputable section

theorem rank_of_enum_eq (x : ℕ→Ray) (v : Vertex) {n : ℕ} (h : enum x n=v.val) : rank x v=n+1 := by
  have he : enumeration x n=v := Subtype.ext h
  rw [←he,rank_enum]

theorem rank_parent_and_delay (x : ℕ→Ray) (v : Vertex) (hv : 1<v.val) :
    rank x (parent v hv)<rank x v ∧ (v.val%2=1→2^(rank x (parent v hv))≤rank x v) := by
  let k := rank x v-1
  have he : enum x k=v.val := enum_rank x v
  have hk : 0<k := by
    by_contra! h
    have hz : k=0 := by omega
    rw [hz,enum_zero] at he; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hk
  have hrk : k=n+1 := by omega
  rw [hrk] at he
  have hr : rank x v=n+2 := rank_of_enum_eq x v he
  have hs := enum_succ_spec x n
  have hp := hs.2.2.1
  rw [he] at hp
  obtain ⟨i,hi,hei⟩ := (hist_mem_iff x n _).mp hp
  have hpr : rank x (parent v hv)=i+1 := rank_of_enum_eq x _ hei
  refine ⟨by rw [hpr,hr]; omega,fun ho=>?_⟩
  have hE := hs.2.2.2
  rw [he] at hE
  rcases hE with hev|hev
  · omega
  · have hh : (hist x n).idxOf (v.val/2)=i := by rw [←hei,enum_idxOf x hi]
    rw [hh,hist_length] at hev
    rw [hpr,hr]; exact hev

def child (v : Vertex) (b : Bool) : Vertex := ⟨2*v.val+bit b,by have := v.property; omega⟩
theorem parent_child (v : Vertex) (b : Bool) :
    parent (child v b) (by change 1<2*v.val+bit b; have := v.property; omega)=v := by
  apply Subtype.ext
  change (2*v.val+bit b)/2=v.val
  have h:=bit_le b; omega
theorem rank_child_lt (x : ℕ→Ray) (v : Vertex) (b : Bool) : rank x v<rank x (child v b) := by
  have hv : 1<(child v b).val := by change 1<2*v.val+bit b; have:=v.property; omega
  have h := (rank_parent_and_delay x (child v b) hv).1
  simpa only [parent_child] using h
theorem rank_right_delay (x : ℕ→Ray) (v : Vertex) :
    2^(rank x v)≤rank x (child v true) := by
  have hv : 1<(child v true).val := by change 1<2*v.val+bit true; have:=v.property; omega
  have hm : (child v true).val%2=1 := by change (2*v.val+1)%2=1; omega
  simpa only [parent_child] using (rank_parent_and_delay x (child v true) hv).2 hm

-- The zero continuation cannot change membership in a pre-existing, shorter
-- cylinder. This is the exact relation used for empirical frequencies.
theorem extends_zeros {u v k : ℕ} (hv : 0<v) (huv : u≤v) :
    Extends u (zeros v k) ↔ Extends u v := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i≤k
    · have he : zeros v k/2^i=v*2^(k-i) := by
        calc
          _ = v*2^(k-i)*2^i/2^i := by unfold zeros; rw [mul_assoc,←pow_add,Nat.sub_add_cancel h]
          _ = _ := Nat.mul_div_cancel _ (by positivity : 0<2^i)
      rw [he] at hi
      have hik : i=k := by
        by_contra hne
        have hle : 2≤2^(k-i) := by
          exact (show 2≤2^1 by decide).trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
        have hh := Nat.mul_le_mul_left v hle
        omega
      subst i
      simp at hi
      rw [←hi]
      exact extends_refl _
    · have hik : k ≤ i := by omega
      have he : zeros v k/2^i=v/2^(i-k) := by
        calc
          _ = (v*2^k)/(2^k*2^(i-k)) := by unfold zeros; rw [←pow_add,show k+(i-k)=i by omega]
          _ = _ := by rw [←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity : 0<2^k)]
      exact ⟨i-k,he.symm.trans hi⟩
  · intro h
    apply extends_trans h
    exact ⟨k,by unfold zeros; exact Nat.mul_div_cancel _ (by positivity)⟩

theorem eventually_nonforced_match (x : ℕ→Ray) (u : Vertex) :
    ∃ N,∀ n≥N,¬Force n→(Extends u.val (enum x n) ↔ x n∈Cylinder u.val) := by
  obtain ⟨N,hN⟩:=eventually_all_below x (2^(u.val+1))
  refine ⟨N+1,fun n hn hf=>?_⟩
  obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
  have hj : N≤j := by omega
  let h:=hist x j
  let y:=x (j+1)
  have he : enum x (j+1)=fallback h y := choose_unforced _ (by simpa [h] using hf)
  have hpre : u.val<missDepth h y := by
    by_contra! hle
    have hlt : node y (missDepth h y)<2^(u.val+1) :=
      (node_upper y _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    have hm : node y (missDepth h y)∈h :=
      hist_mem_mono x hj (hN _ (node_pos y _) hlt)
    exact (Nat.find_spec (exists_ray_miss h y)) hm
  let d:=missDepth h y-1
  have hd : u.val≤d := by unfold d; omega
  have ha : u.val≤anchor h y := hd.trans ((Nat.le_succ d).trans (node_ge_succ y d))
  rw [he]
  change Extends u.val (zeros (anchor h y) (missZero h _ (anchor_pos h y))) ↔ y∈Cylinder u.val
  rw [extends_zeros (anchor_pos h y) ha]
  change Extends u.val (node y d) ↔ ∃ k,node y k=u.val
  rw [extends_node_iff u.property]
  constructor
  · rintro ⟨i,_,hi⟩; exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    have hl := node_ge_succ y i
    exact ⟨i,by omega,hi⟩

local instance : DecidablePred Force := fun n=>Classical.propDecidable _

theorem force_card_bound (n : ℕ) :
    ((Finset.range n).filter Force).card≤n.sqrt+1 := by
  classical
  have hs : (Finset.range n).filter Force⊆(Finset.range (n.sqrt+1)).image (fun j=>j*j) := by
    intro k hk
    obtain ⟨hk1,j,hj⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),hj⟩
    exact Nat.le_sqrt.mpr (by rw [hj]; exact (Finset.mem_range.mp hk1).le)
  calc
    _ ≤ ((Finset.range (n.sqrt+1)).image (fun j=>j*j)).card := Finset.card_le_card hs
    _ ≤ (Finset.range (n.sqrt+1)).card := Finset.card_image_le
    _ = _ := Finset.card_range _

#print axioms rank_parent_and_delay
#print axioms rank_right_delay
#print axioms eventually_nonforced_match
#print axioms force_card_bound
end
end PB
