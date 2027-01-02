import Labels
import Cycle
noncomputable section
namespace BL
variable {K : Type*} [DecidableEq K]
def adj (σ : Equiv.Perm (Cap K)) (v w : Vertex K) : Prop := w∈(nb σ v).map Prod.fst
lemma reverse_weight (σ : Equiv.Perm (Cap K)) (v w : Vertex K) (c : ℝ) (h : (w,c)∈nb σ v) :
    ∃ d : ℝ, (v,d)∈nb σ w ∧ mass v*c=mass w*d := by
  cases v with
  | old j s =>
    cases s <;> simp only [nb,List.mem_cons,List.mem_nil_iff,or_false] at h <;>
      rcases h with (h|h|h|h|h|h|h) <;> cases h <;>
      first | (refine ⟨27/7,?_⟩; norm_num [nb,mass,outer,Matrix.cons_val_two,Matrix.cons_val_three,Fin.add_def,Fin.sub_def]; done)
            | (refine ⟨1,?_⟩; norm_num [nb,mass,outer,Matrix.cons_val_two,Matrix.cons_val_three,Fin.add_def,Fin.sub_def]; done)
            | (refine ⟨5,?_⟩; norm_num [nb,mass,outer,Matrix.cons_val_two,Matrix.cons_val_three,Fin.add_def,Fin.sub_def]; done)
  | a j i =>
    simp only [nb,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with (h|h|h|h|h) <;> cases h
    · refine ⟨1,?_⟩; fin_cases i <;> norm_num [nb,mass,Fin.add_def,Fin.sub_def] <;> decide
    · refine ⟨1,?_⟩; fin_cases i <;> norm_num [nb,mass,Fin.add_def,Fin.sub_def] <;> decide
    · exact ⟨3/2,by norm_num [nb,mass]⟩
    · refine ⟨1,?_⟩; fin_cases i <;> norm_num [nb,mass,outer,Fin.add_def,Fin.sub_def,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff]
    · refine ⟨1,?_⟩; fin_cases i <;> norm_num [nb,mass,outer,Fin.add_def,Fin.sub_def,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff]
  | b j i =>
    simp only [nb,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with (h|h|h) <;> cases h
    · refine ⟨1/4,?_⟩; fin_cases i <;> norm_num [nb,mass,Fin.add_def,Fin.sub_def] <;> decide
    · refine ⟨1/4,?_⟩; fin_cases i <;> norm_num [nb,mass,Fin.add_def,Fin.sub_def] <;> decide
    · exact ⟨3,by norm_num [nb,mass]⟩
lemma adj_symm (σ : Equiv.Perm (Cap K)) {v w : Vertex K} (h : adj σ v w) : adj σ w v := by
  rcases List.mem_map.mp h with ⟨⟨w',c⟩,hc,rfl⟩
  obtain ⟨d,hd,_⟩ := reverse_weight σ v w' c hc
  exact List.mem_map.mpr ⟨(v,d),hd,rfl⟩
lemma adj_nodup (σ : Equiv.Perm (Cap K)) (hne : ∀j, σ j≠j) (h2 : ∀j,σ (σ j)≠j) (v : Vertex K) :
    ((nb σ v).map Prod.fst).Nodup := by
  have hprev (j : Cap K) : σ.symm j≠j := by intro h; exact hne j (by simpa using (congrArg σ h).symm)
  have hdiff (j : Cap K) : σ j≠σ.symm j := by intro h; exact h2 j (by rw [h]; simp)
  cases v with
  | old j s => cases s <;> simp [nb,List.nodup_cons,hne,hprev,hdiff,Ne.symm (hprev j),Ne.symm (hdiff j)]
  | a j i => fin_cases i <;> simp [nb,outer,Fin.add_def,Fin.sub_def,Matrix.cons_val_two,Matrix.cons_val_three,List.nodup_cons,hne,Ne.symm (hne j)]
  | b j i => fin_cases i <;> simp [nb,Fin.add_def,Fin.sub_def,List.nodup_cons]
lemma adj_no_loop (σ : Equiv.Perm (Cap K)) (hne : ∀j, σ j≠j) (v : Vertex K) : ¬ adj σ v v := by
  have hprev (j : Cap K) : σ.symm j≠j := by intro h; exact hne j (by simpa using (congrArg σ h).symm)
  cases v with
  | old j s => cases s <;> simp [adj,nb,Ne.symm (hne j),Ne.symm (hprev j)]
  | a j i => fin_cases i <;> simp [adj,nb,outer,Fin.add_def,Fin.sub_def,Matrix.cons_val_two,Matrix.cons_val_three]
  | b j i => fin_cases i <;> simp [adj,nb,Fin.add_def,Fin.sub_def]
end BL
