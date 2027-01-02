import Base
noncomputable section
namespace BL
open List
def weighted (σ : Equiv.Perm (Cap K)) (f : Vertex K→ℝ) (v : Vertex K) : ℝ := ((nb σ v).map fun w => w.2 * f w.1).sum
lemma baseline_eq (σ : Equiv.Perm (Cap K)) (v : Vertex K) : weighted σ baseline v=baseline v := by
  cases v with
  | old j s => cases s <;> norm_num [weighted,nb,baseline,sign,base, Fin.add_def, Fin.sub_def, Matrix.cons_val_two, Matrix.cons_val_three]
  | a j i => fin_cases i <;> norm_num [weighted,nb,baseline,sign,base,outer, Fin.add_def, Fin.sub_def, Matrix.cons_val_two, Matrix.cons_val_three]
  | b j i => fin_cases i <;> norm_num [weighted,nb,baseline,base, Fin.add_def, Fin.sub_def, Matrix.cons_val_two, Matrix.cons_val_three]
lemma mode_eq [DecidableEq K] (σ : Equiv.Perm (Cap K)) (k : K) (v : Vertex K) : weighted σ (mode k) v=mode k v := by
  cases v with
  | old j s => cases s <;> simp [weighted,nb,mode,parity] <;> ring
  | a j i => fin_cases i <;> simp [weighted,nb,mode,parity,outer] <;> ring
  | b j i => fin_cases i <;> simp [weighted,nb,mode,parity] <;> ring
lemma label_eq [DecidableEq K] (σ : Equiv.Perm (Cap K)) (v : Vertex K) (k : Option K) :
    weighted σ (fun v => label v k) v=label v k := by
  cases k with
  | none => exact baseline_eq σ v
  | some k => exact mode_eq σ k v
lemma positive (σ : Equiv.Perm (Cap K)) (v : Vertex K) (w : Vertex K × ℝ) (hw : w∈nb σ v) : 0<w.2 := by
  cases v with
  | old j s => cases s <;> simp [nb] at hw <;> rcases hw with (h|h|h|h|h|h|h) <;> rw [h] <;> norm_num
  | a j i => simp [nb] at hw; rcases hw with (h|h|h|h|h) <;> rw [h] <;> norm_num
  | b j i => simp [nb] at hw; rcases hw with (h|h|h) <;> rw [h] <;> norm_num
lemma mass_pos (v : Vertex K) : 0 < mass v := by cases v <;> norm_num [mass]
end BL
