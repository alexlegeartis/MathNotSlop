import Pivot
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E} (m : Marks G ι)
lemma activate_one (Z T : Layout m) (i : ι) (ht : Good m T.rot) (hz : B G Z.rot (m.c i)=0) :
    ∃ S : Rotation G, B G S (m.c i)≠0 ∧ (∀ j, j≠i → B G S (m.c j)=B G Z.rot (m.c j)) ∧
      rnk (B G Z.rot) ≤ rnk (B G S) := by
  classical
  have ex : ∃ d ∈ mismatches m Z T i, ell G d ≠ 0 := by
    by_contra! neg
    apply ht i
    rw [← row_difference m Z T i,hz,Finset.sum_eq_zero neg,zero_add]
  obtain ⟨d,hd,ne⟩ := ex
  let v := G.atv d
  have own : m.owner v = some i ∧ ∀ j, ell G d (m.c j)=0 := by
    rcases (mem_mismatch m Z T i d).mp hd with l|r
    · have H := (Finset.mem_filter.mp l.1).2
      exact ⟨H.1,layout_off_right m Z H.2⟩
    · have H := (Finset.mem_filter.mp r.1).2
      exact ⟨H.1,layout_off_right m T H.2⟩
  obtain ⟨hv,off⟩ := own
  have ea (j : ι) : ell G (m.a v) (m.c j) = if j=i then 1 else 0 := by
    split
    · subst j; exact eval_a m hv
    · exact eval_other m (m.av v i hv) hv (by assumption)
  have mem := ((layout_valid_some m Z hv).2 d).mpr rfl
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  have lr : d ∈ Z.left v ∨ d ∈ Z.right v := by
    rcases mem with l|a|r|b
    · exact Or.inl l
    · exact False.elim (zero_ne_one ((off i).symm.trans (by exact (congrArg (fun x => ell G x (m.c i)) a).trans (eval_a m hv))))
    · exact Or.inr r
    · exact False.elim (zero_ne_one ((off i).symm.trans (by exact (congrArg (fun x => ell G x (m.c i)) b).trans (eval_b m hv))))
  have form : Z.rot.lists v = Z.left v ++ (m.a v :: (Z.right v ++ [m.b v])) :=
    assembled_some m hv _ _
  rcases lr with l|r
  · obtain ⟨P,U,h⟩ := List.append_of_mem l
    refine pivot m Z.rot i v d P [] (U++[m.a v]) (Z.right v++[m.b v]) ?_ (Or.inl rfl) off ne ?_ hz
    · rw [form,h]; simp [List.append_assoc]
    intro j
    have hu := tot_zero_eval (ell G) (m.c j) U (fun x hx => layout_off_left m Z
      (v:=v) (d:=x) (by rw [h]; simp [hx]) j)
    simp [hu,ea j]
  obtain ⟨U,Q,h⟩ := List.append_of_mem r
  refine pivot m Z.rot i v d (Z.left v) (m.a v::U) [] (Q++[m.b v]) ?_ (Or.inr rfl) off ne ?_ hz
  · rw [form,h]; simp [List.append_assoc]
  intro j
  have hu := tot_zero_eval (ell G) (m.c j) U (fun x hx => layout_off_right m Z
    (v:=v) (d:=x) (by rw [h]; simp [hx]) j)
  simp [hu,ea j]
end
end Interp
