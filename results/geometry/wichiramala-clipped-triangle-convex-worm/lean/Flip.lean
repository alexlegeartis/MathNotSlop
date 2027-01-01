import Core
namespace Wichiramala

-- Symmetry of the actual four vertices under the vertical midpoint reflection.
lemma reverse_vertex (i:Fin 4):
    ∃ j:Fin 4,v j=(1108/2900-(v i).1,(v i).2):=by
  fin_cases i
  · exact ⟨3,by apply Prod.ext <;> norm_num [v,Fin.ext_iff]⟩
  · exact ⟨2,by apply Prod.ext <;> norm_num [v,Fin.ext_iff]⟩
  · exact ⟨1,by apply Prod.ext <;> norm_num [v,Fin.ext_iff]⟩
  · exact ⟨0,by apply Prod.ext <;> norm_num [v,Fin.ext_iff]⟩

theorem flip_fits (e t : Pt)
    (h : ∀ i : Fin 4, Cut (place e t ((v i).1, -(v i).2))) :
    Fits (-e.1, -e.2) (t.1 + e.1*(1108/2900), t.2 + e.2*(1108/2900)) := by
  intro i
  obtain ⟨j,hj⟩:=reverse_vertex i
  have heq : place (-e.1, -e.2) (t.1 + e.1*(1108/2900), t.2 + e.2*(1108/2900)) (v i) =
      place e t ((v j).1, -(v j).2) := by
    rw [hj]
    apply Prod.ext <;> simp [place, rot] <;> ring
  rw [heq]
  exact h j

theorem flip_unit {e : Pt} (h : Unit e) : Unit (-e.1, -e.2) := by
  simpa [Unit] using h
end Wichiramala
