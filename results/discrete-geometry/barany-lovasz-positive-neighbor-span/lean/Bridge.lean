import GlobalPairs
namespace BL
noncomputable section
variable {m : ℕ} (hm : 2 ≤ m)
def lePair (v w : V m) := ∃ i : FIdx m, listedEdge hm i v w
lemma prev_next4 (i : Fin 4) : i-1+1=i := by fin_cases i <;> decide
lemma turn {v w : V m} (h : lePair hm v w) : lePair hm w v := by
  obtain ⟨s|⟨j,f⟩,h⟩ := h
  · obtain ⟨j,hj⟩ := h
    exact ⟨.inl s,j,by rcases hj with ⟨h1,h2⟩|⟨h1,h2⟩; exact Or.inr ⟨h2,h1⟩; exact Or.inl ⟨h2,h1⟩⟩
  · obtain ⟨e,he,hh⟩ := h
    exact ⟨.inr (j,f),e,he,by rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩; exact Or.inr ⟨h2,h1⟩; exact Or.inl ⟨h2,h1⟩⟩
lemma avL (j : Cap (Fin m)) (i : Fin 4) :
    lePair hm (.a j i) (outer (cycle hm) j i) :=
  ⟨.inr (j,.va i),(.a i,.v i),by simp [localEdges],Or.inl ⟨rfl,rfl⟩⟩
lemma avR (j : Cap (Fin m)) (i : Fin 4) :
    lePair hm (.a j i) (outer (cycle hm) j (i+1)) :=
  ⟨.inr (j,.va i),(.v (i+1),.a i),by simp [localEdges],Or.inr ⟨rfl,rfl⟩⟩
lemma aaL (j : Cap (Fin m)) (i : Fin 4) :
    lePair hm (.a j i) (.a j (i+1)) :=
  ⟨.inr (j,.av i),(.a i,.a (i+1)),by simp [localEdges],Or.inl ⟨rfl,rfl⟩⟩
lemma bbL (j : Cap (Fin m)) (i : Fin 4) :
    lePair hm (.b j i) (.b j (i+1)) :=
  ⟨.inr (j,.ab i),(.b (i+1),.b i),by simp [localEdges],Or.inr ⟨rfl,rfl⟩⟩
lemma abL (j : Cap (Fin m)) (i : Fin 4) :
    lePair hm (.a j i) (.b j i) :=
  ⟨.inr (j,.ab i),(.b i,.a i),by simp [localEdges],Or.inr ⟨rfl,rfl⟩⟩
lemma vertL (j : Cap (Fin m)) :
    lePair hm (.old j false) (.old j true) :=
  ⟨.inr (j,.va 3),(.v 3,.v (3+1)),by simp [localEdges],Or.inl ⟨rfl,rfl⟩⟩
lemma horizL (j : Cap (Fin m)) (s : Bool) :
    lePair hm (.old j s) (.old (cycle hm j) s) :=
  ⟨.inl s,j,Or.inl ⟨rfl,rfl⟩⟩
lemma nb_to_listed (v w : V m) (h : adj (cycle hm) v w) : lePair hm v w := by
  cases v with
  | old j s =>
    have back (s : Bool) : lePair hm (.old j s) (.old ((cycle hm).symm j) s) := by
      simpa using turn hm (horizL hm ((cycle hm).symm j) s)
    cases s <;> simp only [adj,nb,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at h <;>
      rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact horizL hm j false
    · exact back false
    · exact vertL hm j
    · exact turn hm (avR hm j 2)
    · exact turn hm (avL hm j 3)
    · simpa [outer,Fin.add_def,Matrix.cons_val_two] using turn hm (avR hm ((cycle hm).symm j) 1)
    · simpa [outer,Matrix.cons_val_two] using turn hm (avL hm ((cycle hm).symm j) 2)
    · exact horizL hm j true
    · exact back true
    · exact turn hm (vertL hm j)
    · exact turn hm (avL hm j 0)
    · exact turn hm (avR hm j 3)
    · simpa [outer] using turn hm (avR hm ((cycle hm).symm j) 0)
    · simpa [outer] using turn hm (avL hm ((cycle hm).symm j) 1)
  | a j i =>
    simp only [adj,nb,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · simpa only [prev_next4] using turn hm (aaL hm j (i-1))
    · exact aaL hm j i
    · exact abL hm j i
    · exact avL hm j i
    · exact avR hm j i
  | b j i =>
    simp only [adj,nb,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl
    · simpa only [prev_next4] using turn hm (bbL hm j (i-1))
    · exact bbL hm j i
    · exact turn hm (abL hm j i)
lemma local_adj (j : Cap (Fin m)) (f : LocalF) (e : LocalV × LocalV)
    (he : e ∈ localEdges f) : adj (cycle hm) (inCap hm j e.1) (inCap hm j e.2) := by
  have aa (i : Fin 4) : adj (cycle hm) (.a j i) (.a j (i+1)) := by simp [adj,nb]
  have bb (i : Fin 4) : adj (cycle hm) (.b j i) (.b j (i+1)) := by simp [adj,nb]
  have av (i : Fin 4) : adj (cycle hm) (.a j i) (outer (cycle hm) j i) := by simp [adj,nb]
  have av' (i : Fin 4) : adj (cycle hm) (.a j i) (outer (cycle hm) j (i+1)) := by simp [adj,nb]
  have ab (i : Fin 4) : adj (cycle hm) (.a j i) (.b j i) := by simp [adj,nb]
  have vv (i : Fin 4) : adj (cycle hm) (outer (cycle hm) j i) (outer (cycle hm) j (i+1)) := by
    fin_cases i <;> norm_num [adj,nb,outer,Fin.add_def,Matrix.cons_val_two,Matrix.cons_val_three]
  cases f with
  | va i =>
    simp only [localEdges,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact vv i
    · exact adj_symm _ (av' i)
    · exact av i
  | av i =>
    simp only [localEdges,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact aa i
    · exact av (i+1)
    · exact adj_symm _ (av' i)
  | ab i =>
    simp only [localEdges,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact aa i
    · exact ab (i+1)
    · exact adj_symm _ (bb i)
    · exact adj_symm _ (ab i)
  | top =>
    simp only [localEdges,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact bb 0
    · exact bb 1
    · exact bb 2
    · exact bb 3
lemma adj_iff_listed (v w : V m) : adj (cycle hm) v w ↔ ∃ i : FIdx m, listedEdge hm i v w := by
  refine ⟨nb_to_listed hm v w,?_⟩
  rintro ⟨s|⟨j,f⟩,h⟩
  · obtain ⟨j,hj⟩ := h
    have z : adj (cycle hm) (.old j s) (.old (cycle hm j) s) := by cases s <;> simp [adj,nb]
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z
    · exact adj_symm _ z
  · obtain ⟨e,he,hp⟩ := h
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact local_adj hm j f e he
    · exact adj_symm _ (local_adj hm j f e he)
end
end BL
