import Masks
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

/-- Genuine prefix and suffix words, with precisely the coordinates
retained by the original conditional law (no padded bits in these types). -/
abbrev PrefixWord {m : ℕ} (i : Coord m) := {k : Coord m // num k≤num i}→Bool
abbrev SuffixWord {m : ℕ} (j : Coord m) := {k : Coord m // num j≤num k}→Bool

def prefixBits {m : ℕ} (i : Coord m) (x : BlockWord m) : PrefixWord i := fun k=>bit x k.val
def suffixBits {m : ℕ} (j : Coord m) (x : BlockWord m) : SuffixWord j := fun k=>bit x k.val

theorem prefixBits_eq_iff {m : ℕ} (i : Coord m) (x h : BlockWord m) :
    prefixBits i x=prefixBits i h↔prefixMask i x=prefixMask i h := by
  rw [prefix_eq_iff]
  constructor
  · intro he k hk; exact congrFun he ⟨k,hk⟩
  · intro he; funext k; exact he k.val k.property

def padSuffix {m : ℕ} (j : Coord m) (z : SuffixWord j) : BlockWord m :=
  fun r=>(if h : num j≤num (r,false) then z ⟨(r,false),h⟩ else false,
    if h : num j≤num (r,true) then z ⟨(r,true),h⟩ else false)

theorem padSuffix_left {m : ℕ} (j : Coord m) (z : SuffixWord j) :
    suffixBits j (padSuffix j z)=z := by
  funext k
  rcases k with ⟨⟨r,b⟩,hk⟩
  cases b <;> simp [suffixBits,padSuffix,bit,hk]

theorem padSuffix_injective {m : ℕ} (j : Coord m) : Injective (padSuffix j) := by
  intro x y he
  have H := congrArg (suffixBits j) he
  rwa [padSuffix_left,padSuffix_left] at H

theorem suffix_pad {m : ℕ} (j : Coord m) (x : BlockWord m) :
    padSuffix j (suffixBits j x)=suffixMask j x := by
  funext r
  apply Prod.ext
  · by_cases h : num j≤num (r,false) <;> simp [padSuffix,suffixBits,bit,suffixMask,tailLocal,maskPair,h]
  · by_cases h : num j≤num (r,true) <;> simp [padSuffix,suffixBits,bit,suffixMask,tailLocal,maskPair,h]

theorem condition_fiber_eq {X Y Z : Type*} [Fintype X] (w : Weight X) (f : X→Y) (g : X→Z) (h : X)
    (he : ∀x,f x=f h↔g x=g h) : conditional w f (f h)=conditional w g (g h) := by
  classical
  have hres : restrictWeight w f (f h)=restrictWeight w g (g h) := by
    funext x; simp [restrictWeight,he x]
  have hmass : pushWeight w f (f h)=pushWeight w g (g h) := by
    rw [←restrict_sum,←restrict_sum,hres]
  funext x
  simp only [conditional,hres,hmass]

theorem push_comp {X Y Z : Type*} [Fintype X] [Fintype Y] (w : Weight X)
    (f : X→Y) (g : Y→Z) (z : Z) :
    pushWeight (pushWeight w f) g z=pushWeight w (g ∘ f) z := by
  classical
  unfold pushWeight mass
  simp only [Set.mem_ofPred_eq,Function.comp_apply]
  have H (y : Y) : (if g y=z then ∑x,if f x=y then w x else 0 else 0)=
    ∑x,if g y=z∧f x=y then w x else 0 := by
    by_cases h : g y=z <;> simp [h]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · simp

theorem push_inj_at {X Y : Type*} [Fintype X] (w : Weight X) {f : X→Y} (hf : Injective f) (x : X) :
    pushWeight w f (f x)=w x := by
  classical
  unfold pushWeight mass
  simp only [Set.mem_ofPred_eq,hf.eq_iff]
  simp

theorem push_offrange {X Y : Type*} [Fintype X] (w : Weight X) (f : X→Y) (y : Y)
    (hy : ∀x,f x≠y) : pushWeight w f y=0 := by
  classical
  simp [pushWeight,mass,hy]

/-- Injective zero-padding of the true suffix does not alter its actual
finite total variation, including all impossible padded assignments. -/
theorem tv_injective_push {X Y : Type*} [Fintype X] [Fintype Y] (w v : Weight X)
    {f : X→Y} (hf : Injective f) :
    tv (pushWeight w f) (pushWeight v f)=tv w v := by
  classical
  have H (y : Y) : |pushWeight w f y-pushWeight v f y|=pushWeight (fun x=>|w x-v x|) f y := by
    by_cases he : ∃x,f x=y
    · obtain ⟨x,hx⟩ := he
      simp only [←hx,push_inj_at _ hf]
    · have hne : ∀x,f x≠y := not_exists.mp he
      rw [push_offrange w f y hne,push_offrange v f y hne,push_offrange _ f y hne]
      simp
  unfold tv
  simp_rw [H,push_total]

def sourceSuffixLaw {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h : BlockWord m) :
    Weight (SuffixWord j) :=
  pushWeight (conditional w (prefixBits i) (prefixBits i h)) (suffixBits j)

def paddedSuffixLaw {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h : BlockWord m) :
    Weight (BlockWord m) :=
  pushWeight (conditional w (prefixMask i) (prefixMask i h)) (suffixMask j)

theorem padded_eq_push {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h : BlockWord m) :
    paddedSuffixLaw w i j h=pushWeight (sourceSuffixLaw w i j h) (padSuffix j) := by
  have H := condition_fiber_eq w (prefixBits i) (prefixMask i) h (fun x=>prefixBits_eq_iff i x h)
  funext z
  unfold paddedSuffixLaw sourceSuffixLaw
  rw [H,push_comp]
  congr 1; funext x
  exact (suffix_pad j x).symm

theorem sourceTV_eq_padded {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h k : BlockWord m) :
    tv (sourceSuffixLaw w i j h) (sourceSuffixLaw w i j k)=
      tv (paddedSuffixLaw w i j h) (paddedSuffixLaw w i j k) := by
  rw [padded_eq_push,padded_eq_push,tv_injective_push _ _ (padSuffix_injective j)]

/-- This is exactly agreement of the two conditioning histories before
the i-th coordinate. Every genuine prefix can be extended to a full word. -/
def SameBefore {m : ℕ} (i : Coord m) (h k : BlockWord m) : Prop :=
  ∀r,num r<num i→bit h r=bit k r

def sourceEtaRaw {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (h k : BlockWord m) : ℝ :=
  tv (sourceSuffixLaw w i j h) (sourceSuffixLaw w i j k)

end
end Kontorovich
