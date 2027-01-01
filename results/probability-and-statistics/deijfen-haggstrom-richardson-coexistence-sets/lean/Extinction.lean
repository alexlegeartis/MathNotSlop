module
public import Old
public import RealRace
@[expose] public section
open Set Finset
namespace DH
namespace Run
variable {L : Segment→ℕ} {lam : ℝ} (R : Run L lam)

def BothInfinite : Prop := {v | R.color v=false}.Infinite ∧ {v | R.color v=true}.Infinite

theorem terminal_infinite (hL : ∀ s,2≤L s) {N i : ℕ} (hN : R.SeedBefore N)
    (hi : 0<i) (hia : i≤active N)
    (hp : ∀ n≥N,Pattern (R.terminal_model hL hN).colors n i) :
    R.BothInfinite := by
  let T:=R.terminal_model hL hN
  let f : ℕ→Vertex L:=fun k=>.inl (mainTerm (N+k))
  let g : ℕ→Vertex L:=fun k=>.inl (term (N+k) i (hia.trans (active_mono (Nat.le_add_right _ _))))
  have hf : Function.Injective f := by
    intro a b he
    have hh := congrArg (Vertex.level (L:=L)) he
    change N+a=N+b at hh
    omega
  have hg : Function.Injective g := by
    intro a b he
    have hh := congrArg (Vertex.level (L:=L)) he
    change N+a=N+b at hh
    omega
  constructor
  · apply (Set.infinite_range_of_injective hf).mono
    rintro v ⟨k,rfl⟩
    have hh := hp (N+k) (by omega) 0 (Nat.zero_le _)
    rw [T.colors_valid _ _ (Nat.zero_le _)] at hh
    exact (by simpa [f,T,terminal_model,mainTerm,beq_eq_false_iff_ne.mpr (Ne.symm (ne_of_gt hi))] using hh)
  · apply (Set.infinite_range_of_injective hg).mono
    rintro v ⟨k,rfl⟩
    have hh := hp (N+k) (by omega) i (hia.trans (active_mono (Nat.le_add_right _ _)))
    rw [T.colors_valid _ _ (hia.trans (active_mono (Nat.le_add_right _ _)))] at hh
    exact (by simpa [g,T,terminal_model] using hh)

/-- Edge endpoints can leave the finite prefix only through a terminal
of its last level, not through an old path's interior. -/
theorem crossing_vertex {n : ℕ} {e : Edge L} {u v : Vertex L}
    (hu : u.level≤n) (hv : n<v.level) (he : Incident e u v) :
    ∃ t : Terminal,t.val.1=n ∧ u=.inl t := by
  have hlo := point_level e.1 e.2.val e.2.isLt.le
  have hhi := point_level e.1 (e.2.val+1) e.2.isLt
  have hu' : e.1.stage≤u.level ∧ u.level≤e.1.stage+1 := by
    rcases he with ⟨h,_⟩|⟨_,h⟩
    · exact h ▸ hlo
    · exact h ▸ hhi
  have hv' : e.1.stage≤v.level ∧ v.level≤e.1.stage+1 := by
    rcases he with ⟨_,h⟩|⟨h,_⟩
    · exact h ▸ hhi
    · exact h ▸ hlo
  have hs : e.1.stage=n := by omega
  have huEq : u.level=n := by omega
  cases u with
  | inl t => exact ⟨t,huEq,rfl⟩
  | inr p =>
    rcases inner_incident p.property.1 p.property.2 he with ⟨_,heq,_⟩|⟨heq,_⟩
    · have hstage := congrArg (fun e : Edge L=>e.1.stage) heq
      change e.1.stage=p.val.1.stage at hstage
      change p.val.1.stage+1=n at huEq
      omega
    · have hstage := congrArg (fun e : Edge L=>e.1.stage) heq
      change e.1.stage=p.val.1.stage at hstage
      change p.val.1.stage+1=n at huEq
      omega

theorem mono_beyond {n : ℕ} (hN : R.SeedBefore n) (c : Bool)
    (hc : ∀ t : Terminal,t.val.1=n→R.color (.inl t)=c) :
    ∀ v : Vertex L,n<v.level→R.color v=c := by
  classical
  intro v hv
  by_contra hn
  let S:=(R.finite_early (R.time v)).toFinset.filter (fun w=>n<w.level ∧ R.color w≠c)
  have hvS : v∈S := by simp [S,hv,hn]
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image S R.time ⟨v,hvS⟩
  have hh : R.time w≤R.time v ∧ n<w.level ∧ R.color w≠c := by simpa [S] using hw
  obtain ⟨e,u,he,hcol,ht⟩ := R.pred_edge w (hN w hh.2.1)
  have hlt : R.time u<R.time w := by
    rw [ht]
    exact lt_add_of_pos_right _ (div_pos (R.positive _) (rate_pos R.rate_ge _))
  have hu : u.level≤n := by
    by_contra! h
    have huS : u∈S := by simp [S,h,hlt.le.trans hh.1,←hcol,hh.2.2]
    exact (not_lt_of_ge (hmin _ huS)) hlt
  obtain ⟨t,ht,hu⟩ := crossing_vertex hu hh.2.1 he
  exact hh.2.2 (hcol.trans (hu ▸ hc t ht))

theorem terminal_mono_extinction (hL : ∀ s,2≤L s) {N n : ℕ}
    (hN : R.SeedBefore N) (hn : N≤n)
    (hm : ∀ i≤active n,(R.terminal_model hL hN).colors n i=(R.terminal_model hL hN).colors n 0) :
    ¬ R.BothInfinite := by
  let T:=R.terminal_model hL hN
  let c:=T.colors n 0
  have hc : ∀ t : Terminal,t.val.1=n→R.color (.inl t)=c := by
    rintro ⟨⟨k,i⟩,hi⟩ he
    change k=n at he
    subst k
    have hh := hm i hi
    rw [T.colors_valid _ _ hi] at hh
    exact hh
  have hmon := R.mono_beyond (n:=n) (fun v hv=>hN _ (hn.trans_lt hv)) c hc
  intro hInf
  have hf : {v : Vertex L | R.color v≠c}.Finite :=
    (finite_vertices_le L n).subset (by intro v hv; by_contra! h; exact hv (hmon _ (Nat.lt_of_not_ge h)))
  cases h:c
  · have hs : {v : Vertex L | R.color v=true} ⊆ {v : Vertex L | R.color v≠c} := by
      intro v hv; simpa [h,hv]
    exact hInf.2 (hf.subset hs)
  · have hs : {v : Vertex L | R.color v=false} ⊆ {v : Vertex L | R.color v≠c} := by
      intro v hv; simpa [h,hv]
    exact hInf.1 (hf.subset hs)

end Run
#print axioms DH.Run.terminal_infinite
#print axioms DH.Run.terminal_mono_extinction
end DH
