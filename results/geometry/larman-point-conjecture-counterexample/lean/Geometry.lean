import Turn
import Mirrors
import Classify
import Mathlib.Tactic.Module
namespace Larman
noncomputable section
lemma refl_diff (n : V) (k : ℝ) (x y : V) :
    refl n k x-refl n k y = refl n 0 (x-y) := by
  unfold refl
  rw [dot_sub_left]
  module
lemma refl_isometry {n : V} (hn : dot n n=1) (k : ℝ) (x y : V) :
    dot (refl n k x-refl n k y) (refl n k x-refl n k y)=dot (x-y) (x-y) := by
  rw [refl_diff,refl_norm hn]
lemma plane_nonempty {u : V} (hu : u ≠ 0) (c : ℝ) : ∃ x : V, dot x u=c := by
  refine ⟨(c/dot u u) • u,?_⟩
  rw [dot_smul_left,div_mul_cancel₀ _ (dot_pos hu).ne']
lemma fixed_plane_nonempty {u n : V} (hu : u ≠ 0) (hn : dot n n=1) (ho : dot n u=0) (c k : ℝ) :
    ∃ x : V, dot x u=c ∧ dot x n=k := by
  refine ⟨(c/dot u u) • u+k • n,?_⟩
  have H : dot u n=0 := by rw [dot_comm,ho]
  constructor
  · simp [ho,div_mul_cancel₀ _ (dot_pos hu).ne']
  · simp [H,hn]
lemma refl_neg_normal {n x : V} {k : ℝ} (hn : dot n n=1) (hx : dot x n=k) (t : ℝ) :
    refl n k (x+t • n) = x-t • n := by
  unfold refl
  rw [dot_add_left,dot_smul_left,hn,hx]
  module
lemma q_noncentral : q ≠ 0 := by
  intro h
  have he := congrArg Prod.fst h
  norm_num [q] at he

theorem y_mirror : Mirror K ustar (1/4) (0,1,0,0) 0 := by
  refine ⟨by norm_num [dot],by norm_num [dot,ustar],?_⟩
  intro x _
  change F x ≤ 1 ↔ F (refl (0,1,0,0) 0 x) ≤ 1
  rw [reflA (by norm_num [dot]) rfl rfl]
theorem z_mirror : Mirror K ustar (1/4) (0,0,0,1) 0 := by
  refine ⟨by norm_num [dot],by norm_num [dot,ustar],?_⟩
  intro x _
  change F x ≤ 1 ↔ F (refl (0,0,0,1) 0 x) ≤ 1
  rw [reflB (by norm_num [dot]) rfl rfl]

def e₂ : V := (0,1,0,0)
def gammaNormal : V := (1,0,0,0)
theorem faulty_implication_example :
    Mirror K gammaNormal (1/8) e₃ 0 ∧ dot e₂ e₃=0 ∧ e₂ ≠ 0 ∧
      ∀ t : ℝ, dot (q+t • e₂) gammaNormal=1/8 ∧
        refl e₃ 0 (q+t • e₂)=q+t • e₂ := by
  refine ⟨⟨by norm_num [dot,e₃],by norm_num [dot,e₃,gammaNormal],?_⟩,
    by norm_num [dot,e₂,e₃],?_,?_⟩
  · intro x _
    change F x ≤ 1 ↔ F (refl e₃ 0 x) ≤ 1
    rw [reflB (by norm_num [dot,e₃]) rfl rfl]
  · intro h
    have H := congrArg (fun x : V => x.2.1) h
    norm_num [e₂] at H
  · intro t
    constructor
    · simp [q,e₂,gammaNormal,dot,smul_eq_mul]
    · apply (fixed_refl (by norm_num [dot,e₃]) _ _).mpr
      simp [q,e₂,e₃,dot,smul_eq_mul]
end
end Larman
