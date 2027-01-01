module
public import Application
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset Filter
namespace DH
abbrev ray : GraphData where
  V := ℕ
  E := ℕ
  lo := id
  hi := Nat.succ
  countV := inferInstance
  countE := inferInstance
  loopless := fun e=>Nat.ne_of_lt (Nat.lt_succ_self _)
  simple := by
    intro e f h
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact h₁
    · dsimp at h₁ h₂; omega
  connected := by
    let Adj : ℕ→ℕ→Prop := fun u v=>∃ e,(e=u ∧ e+1=v) ∨ (e=v ∧ e+1=u)
    have h₀ (n : ℕ) : Relation.ReflTransGen Adj 0 n := by
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih => exact ih.tail ⟨n,Or.inl ⟨rfl,rfl⟩⟩
    have hr (n : ℕ) : Relation.ReflTransGen Adj n 0 := by
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih => exact ih.head ⟨n,Or.inr ⟨rfl,rfl⟩⟩
    exact fun u v=>(hr u).trans (h₀ v)
  degree := 2
  degree_bound := by
    intro u
    refine ⟨{u-1,u+1},by exact (card_insert_le _ _).trans (by simp),?_⟩
    intro v h
    obtain ⟨e,he⟩ := h
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · change (e:ℕ)=(u:ℕ) at h₁
      change e+1=v at h₂
      simp [show v=u+1 by omega]
    · change e=v at h₁
      change (e:ℕ)+1=(u:ℕ) at h₂
      simp [show v=u-1 by omega]

theorem ray_exclusion {lam seed mark} (R : ClockRun ray lam seed mark) :
    ¬ R.BothInfinite := by
  classical
  let N : ℕ := R.seed_finite.toFinset.sup id
  have hn : ∀ v : ℕ,N<v→seed v=none := by
    intro v hv
    by_contra ht
    have hh : v≤N := Finset.le_sup (f:=id) (by simpa using ht)
    exact (Nat.not_lt_of_ge hh) hv
  let c:=R.color N
  have hm : ∀ v : ℕ,N<v→R.color v=c := by
    intro v hv
    by_contra h
    let S:=(R.finite_early (R.time v)).toFinset.filter (fun w=>N<w ∧ R.color w≠c)
    have hvS : v∈S := by simp [S,hv,h]
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image S R.time ⟨v,hvS⟩
    have hh : R.time w≤R.time v ∧ N<w ∧ R.color w≠c := by simpa [S] using hw
    obtain ⟨e,u,he,hcol,ht⟩ := R.pred_edge w (hn w hh.2.1)
    have hlt : R.time u<R.time w := by
      rw [ht]
      exact lt_add_of_pos_right _ (div_pos (R.positive _) (rate_pos R.lam_ge _))
    have hu : (u:ℕ)≤N := by
      by_contra h
      have hh' : N<(u:ℕ) := Nat.lt_of_not_ge h
      have huS : u∈S := by simp [S,hh',hlt.le.trans hh.1,←hcol,hh.2.2]
      exact (not_lt_of_ge (hmin _ huS)) hlt
    have arith (a b k n : ℕ) (ha : a≤n) (hb : n<b)
        (he : (k=a ∧ k+1=b) ∨ (k=b ∧ k+1=a)) : a=n := by
      rcases he with h|h <;> omega
    have heq : u=N := arith u w e N hu hh.2.1 he
    exact hh.2.2 (by simpa [heq,c] using hcol)
  intro hInf
  have hf : {v : ℕ | R.color v≠c}.Finite := (Set.finite_le_nat N).subset (by
    intro v hv
    by_contra h
    change ¬ v≤N at h
    exact hv (hm v (Nat.lt_of_not_ge h)))
  rcases hc:c with _|_
  · apply hInf.2
    exact hf.subset (by intro v hv; change R.color v=true at hv; simp [hc,hv])
  · apply hInf.1
    exact hf.subset (by intro v hv; change R.color v=false at hv; simp [hc,hv])

theorem ray_empty (M : RichardsonConstruction) : Coex M ray=∅ := by
  ext lam
  constructor
  · intro hm
    obtain ⟨hl,seed,hf,he,hpos⟩ := hm
    let C:=M ray lam seed hl hf he
    have hn : C.coexEvent=∅ := by
      ext ω
      constructor
      · rintro ⟨R,_,hInf⟩
        exact False.elim (ray_exclusion R hInf)
      · simp
    rw [show (M ray lam seed hl hf he).coexEvent=∅ from hn,measure_empty] at hpos
    exact False.elim ((lt_irrefl _) hpos)
  · simp

#print axioms DH.ray_exclusion
#print axioms DH.ray_empty
end DH
