module
public import Process
@[expose] public section
open scoped BigOperators
open Finset Set
namespace DH
namespace Run
variable {L : Segment→ℕ} {lam : ℝ} (R : Run L lam)

/-- No interior seed: an infection passing along the subdivided segment
is bounded above by the direct crossing time. An interior opponent
would have to originate at the destination, which was then already hit. -/
theorem crossing_forward {s : Segment} (hclear : R.Clear s) :
    R.time (atP L s (L s))≤R.time (atP L s 0)+R.raw s/rate lam (R.color (atP L s 0)) := by
  let c := R.color (atP L s 0)
  let t := R.time (atP L s 0)
  let dest := R.time (atP L s (L s))
  have hr : 0<rate lam c := rate_pos R.rate_ge _
  by_contra! h
  have aux : ∀ k≤L s,R.color (atP L s k)=c ∧ R.time (atP L s k)≤t+R.prefixWeight s k/rate lam c := by
    intro k
    induction k with
    | zero => intro hk; simp [c,t,prefixWeight]
    | succ k ih =>
      intro hk
      have hlt : k<L s := by omega
      obtain ⟨hc,ht⟩ := ih hlt.le
      have hbound := R.local_forward_bound s hlt
      rw [hc] at hbound
      have hh : R.time (atP L s (k+1))≤t+R.prefixWeight s (k+1)/rate lam c := by
        rw [R.prefixWeight_succ,add_div]
        linarith
      have hd : t+R.prefixWeight s (k+1)/rate lam c<dest :=
        lt_of_le_of_lt (add_le_add_right (div_le_div_of_nonneg_right (R.prefixWeight_mono s hk) hr.le) _) h
      by_cases hlast : k+1=L s
      · rw [hlast] at hh
        exact False.elim (not_lt_of_ge hh h)
      · have hk' : k+1<L s := by omega
        refine ⟨?_,hh⟩
        rcases R.interior_origin hclear (k:=k+1) (by omega) hk' with ho|ho
        · exact ho.1
        · have hb : dest≤R.time (atP L s (k+1)) := by
            rw [ho.2]
            exact le_add_of_nonneg_right (div_nonneg (R.suffix_nonneg s hk'.le) (rate_pos R.rate_ge _).le)
          exact False.elim (not_lt_of_ge hb (hh.trans_lt hd))
  exact not_lt_of_ge (aux (L s) le_rfl).2 h

theorem crossing_backward {s : Segment} (hclear : R.Clear s) :
    R.time (atP L s 0)≤R.time (atP L s (L s))+R.raw s/rate lam (R.color (atP L s (L s))) := by
  let c := R.color (atP L s (L s))
  let t := R.time (atP L s (L s))
  let dest := R.time (atP L s 0)
  have hr : 0<rate lam c := rate_pos R.rate_ge _
  by_contra! h
  have aux : ∀ d≤L s, R.color (atP L s (L s-d))=c ∧
      R.time (atP L s (L s-d))≤t+R.suffix s (L s-d)/rate lam c := by
    intro d
    induction d with
    | zero => intro hd; simp [c,t,suffix,raw]
    | succ d ih =>
      intro hd
      let k := L s-(d+1)
      have hk : k<L s := by dsimp [k]; omega
      obtain ⟨hc,ht⟩ := ih (by omega)
      have he : L s-d=k+1 := by dsimp [k]; omega
      rw [he] at hc ht
      have hbound := R.local_backward_bound s hk
      rw [hc] at hbound
      have hh : R.time (atP L s k)≤t+R.suffix s k/rate lam c := by
        rw [R.suffix_succ,add_div]
        linarith
      have hd' : t+R.suffix s k/rate lam c<dest := by
        apply lt_of_le_of_lt _ h
        apply add_le_add_right
        apply div_le_div_of_nonneg_right _ hr.le
        unfold suffix
        linarith [R.prefixWeight_nonneg s k]
      change R.color (atP L s k)=c ∧ _
      by_cases hzero : k=0
      · rw [hzero] at hh
        have hpre : R.prefixWeight s 0=0 := by simp [prefixWeight]
        simp [suffix,hpre] at hh
        exact False.elim (not_lt_of_ge hh h)
      · refine ⟨?_,hh⟩
        rcases R.interior_origin hclear (k:=k) (Nat.pos_of_ne_zero hzero) hk with ho|ho
        · have hb : dest≤R.time (atP L s k) := by
            rw [ho.2]
            exact le_add_of_nonneg_right (div_nonneg (R.prefixWeight_nonneg s k) (rate_pos R.rate_ge _).le)
          exact False.elim (not_lt_of_ge hb (hh.trans_lt hd'))
        · exact ho.1
  have hh := (aux (L s) le_rfl).2
  simp [suffix,prefixWeight] at hh
  exact not_lt_of_ge hh h

theorem segment_bounds (hL : ∀ s,2≤L s) {s : Segment} (hclear : R.Clear s) :
    R.time (.inl s.stop)≤R.time (.inl s.start)+R.raw s/rate lam (R.color (.inl s.start)) ∧
    R.time (.inl s.start)≤R.time (.inl s.stop)+R.raw s/rate lam (R.color (.inl s.stop)) := by
  simpa [atP_last hL] using And.intro (R.crossing_forward hclear) (R.crossing_backward hclear)

/-- Any actual infection of a terminal along a clear incident segment
comes all the way from its other terminal with identical color and
exact summed traversal time. -/
theorem compressed_pred (hL : ∀ s,2≤L s) {t : Terminal}
    (hn : R.seed (.inl t)=none)
    (hc : ∀ s, s.start=t ∨ s.stop=t → R.Clear s) :
    ∃ (s : Segment) (u : Terminal),
      ((s.start=t ∧ s.stop=u) ∨ (s.stop=t ∧ s.start=u)) ∧
      R.color (.inl t)=R.color (.inl u) ∧
      R.time (.inl t)=R.time (.inl u)+R.raw s/rate lam (R.color (.inl u)) := by
  obtain ⟨e,v,he,hec,het⟩ := R.pred_edge _ hn
  rcases terminal_incident hL (incident_symm he) with ⟨hk,ht,hv⟩|⟨hk,ht,hv⟩
  · have hlt : 0<L e.1 := by have := hL e.1; omega
    let s := e.1
    have heq : e=⟨s,⟨0,hlt⟩⟩ := by cases e; congr; exact Fin.ext hk
    have hf : R.Backward s 0 := by
      unfold Backward
      simp only [atP_zero]
      rw [ht,atP_eq _ (by have := hL s; omega),←hv,wAt,dif_pos hlt,←heq]
      exact ⟨hec,het⟩
    obtain ⟨hcol,htime⟩ := R.right_arrival (hc s (Or.inl ht)) 0 hlt hf
    refine ⟨s,s.stop,Or.inl ⟨ht,rfl⟩,?_,?_⟩
    · rw [←ht]; simpa [atP_last hL] using hcol
    · rw [←ht]; simpa [atP_last hL,suffix,prefixWeight] using htime
  · let s := e.1
    have hlt : L s-1<L s := by have := hL s; omega
    have heq : e=⟨s,⟨L s-1,hlt⟩⟩ := by
      rcases e with ⟨r,j⟩
      change j.val+1=L r at hk
      congr
      apply Fin.ext
      change j.val=L r-1
      omega
    have hf : R.Forward s (L s-1) := by
      unfold Forward
      rw [show L s-1+1=L s by have := hL s; omega,atP_last hL,ht,
        atP_eq _ hlt.le,←hv,wAt,dif_pos hlt,←heq]
      exact ⟨hec,het⟩
    obtain ⟨hcol,htime⟩ := R.left_arrival (hc s (Or.inr ht)) (L s-1) hlt hf
    rw [show L s-1+1=L s by have := hL s; omega] at hcol htime
    refine ⟨s,s.start,Or.inr ⟨ht,rfl⟩,?_,?_⟩
    · rw [←ht]; simpa [atP_last hL] using hcol
    · rw [←ht]; simpa [atP_last hL,raw] using htime

#print axioms DH.Run.crossing_forward
#print axioms DH.Run.crossing_backward
#print axioms DH.Run.compressed_pred
end Run
end DH
