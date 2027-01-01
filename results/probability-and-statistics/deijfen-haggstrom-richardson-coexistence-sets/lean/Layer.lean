module
public import Graph
public import Outcome
public import Mathlib.Data.Finset.Max
@[expose] public section
open Finset Set
namespace DH

/-- Terminal view of actual subdivided graph. The exact predecessor and
crossing inequalities must be derived from its edge-clock run;
see Compress.lean. N bounds all initial seeds, including interiors. -/
structure TerminalModel (lam : ℝ) (N : ℕ) where
  lam_ge : 1≤lam
  time : Terminal→ℝ
  color : Terminal→Bool
  raw : Segment→ℝ
  raw_pos : ∀ s,0<raw s
  time_nonneg : ∀ t,0≤time t
  finite_early : ∀ z : ℝ,{t | time t≤z}.Finite
  bounds : ∀ s, N≤s.stage →
    time s.stop≤time s.start+raw s/rate lam (color s.start) ∧
    time s.start≤time s.stop+raw s/rate lam (color s.stop)
  predecessor : ∀ t, N<t.val.1 → ∃ s u,
    ((s.start=t ∧ s.stop=u) ∨ (s.stop=t ∧ s.start=u)) ∧
    color t=color u ∧ time t=time u+raw s/rate lam (color u)

namespace TerminalModel
variable {lam : ℝ} {N : ℕ} (T : TerminalModel lam N)

theorem crossing_level {n : ℕ} {u t : Terminal} {s : Segment}
    (hu : u.val.1≤n) (ht : n<t.val.1)
    (hs : (s.start=t ∧ s.stop=u) ∨ (s.stop=t ∧ s.start=u)) :
    ∃ (i : ℕ) (hi : i≤active (n+1)),s=.vertical n i hi := by
  cases s with
  | vertical k i hi =>
    rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [←h₁] at ht
      rw [←h₂] at hu
      simp [Segment.start,Segment.stop,term] at ht hu
      omega
    · rw [←h₁] at ht
      rw [←h₂] at hu
      simp [Segment.start,Segment.stop,term] at ht hu
      have hk : k=n := by omega
      subst k
      exact ⟨i,hi,rfl⟩
  | bridge r =>
    rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [←h₁] at ht
      rw [←h₂] at hu
      simp [Segment.start,Segment.stop,mainTerm,term] at ht hu
      omega
    · rw [←h₁] at ht
      rw [←h₂] at hu
      simp [Segment.start,Segment.stop,mainTerm,term] at ht hu
      omega

/-- No terminal can be reached beyond the boundary before a whole
vertical segment crosses it. This proof includes later-stage paths by
taking the earliest high-level terminal of the actual run. -/
theorem first_high_bound {n : ℕ} (hn : N≤n) {q : ℝ} (hq : 0≤q)
    (hVert : ∀ i (hi : i≤active (n+1)),q≤T.raw (.vertical n i hi))
    {t : Terminal} (ht : n<t.val.1) : q/lam≤T.time t := by
  classical
  let S := (T.finite_early (T.time t)).toFinset.filter (fun u=>n<u.val.1)
  have htS : t∈S := by simp [S,ht]
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S T.time ⟨t,htS⟩
  have hv' : n<v.val.1 ∧ T.time v≤T.time t := by
    have hh := Finset.mem_filter.mp hv
    exact ⟨hh.2,by simpa using hh.1⟩
  obtain ⟨s,u,hs,_,hT⟩ := T.predecessor v (lt_of_le_of_lt hn hv'.1)
  have hlt : T.time u<T.time v := by
    rw [hT]
    exact lt_add_of_pos_right _ (div_pos (T.raw_pos _) (rate_pos T.lam_ge _))
  have hu : u.val.1≤n := by
    by_contra! h
    have huS : u∈S := by simp [S,h,hlt.le.trans hv'.2]
    exact (not_lt_of_ge (hmin _ huS)) hlt
  obtain ⟨i,hi,he⟩ := crossing_level hu hv'.1 hs
  have hraw := hVert i hi
  rw [←he] at hraw
  have hp := rate_pos T.lam_ge (T.color u)
  have hl : 0<lam := by linarith [T.lam_ge]
  have hdiv : q/lam≤T.raw s/rate lam (T.color u) := by
    apply (div_le_div_iff₀ hl hp).mpr
    exact (mul_le_mul_of_nonneg_left (rate_bounds T.lam_ge _).2 hq).trans
      (mul_le_mul_of_nonneg_right hraw hl.le)
  linarith [T.time_nonneg u,hv'.2]

def GoodTime (n : ℕ) (D : ℝ) : Prop :=
  (∀ t : Terminal,t.val.1≤n → T.time t≤D) ∧
  (∀ i (hi : i≤active (n+1)),lam*D<T.raw (.vertical n i hi))

theorem future_later {n : ℕ} (hn : N≤n) {D : ℝ} (hg : T.GoodTime n D)
    {t u : Terminal} (ht : t.val.1≤n) (hu : n<u.val.1) : T.time t<T.time u := by
  classical
  -- Apply the first-terminal argument with the actual minimum over
  -- the finitely many vertical segment sums.
  let V := (Finset.univ : Finset (Fin (active (n+1)+1))).image
    (fun i=>T.raw (.vertical n i.val (by omega)))
  have hV : V.Nonempty := ⟨T.raw (.vertical n 0 (Nat.zero_le _)),by
    apply Finset.mem_image.mpr
    exact ⟨0,Finset.mem_univ _,rfl⟩⟩
  let q := V.min' hV
  have hqraw : ∀ i (hi : i≤active (n+1)),q≤T.raw (.vertical n i hi) := by
    intro i hi
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp (V.min'_mem hV)
  have hqpos : 0<q := by dsimp [q]; rw [←he]; exact T.raw_pos _
  have hqgt : lam*D<q := by dsimp [q]; rw [←he]; exact hg.2 i.val (by omega)
  have hh := T.first_high_bound hn hqpos.le hqraw hu
  have hl : 0<lam := by linarith [T.lam_ge]
  exact (hg.1 t ht).trans_lt (((lt_div_iff₀ hl).mpr (by linarith [hqgt] : D*lam<q)).trans_le hh)

def colors (n i : ℕ) : Bool :=
  if hi : i≤active n then T.color (term n i hi) else false
theorem colors_valid (n i : ℕ) (hi : i≤active n) :
    T.colors n i=T.color (term n i hi) := by simp [colors,hi]

noncomputable def direct (n i : ℕ) (hi : i≤active (n+1)) : ℝ :=
  let s : Segment := .vertical n i hi
  T.time s.start+T.raw s/rate lam (T.color s.start)

theorem incoming_only {n i : ℕ} (hi : i≤active (n+1)) {s : Segment} {u : Terminal}
    (hs : (s.start=term (n+1) i hi ∧ s.stop=u) ∨
      (s.stop=term (n+1) i hi ∧ s.start=u)) (hu : u.val.1≤n+1) :
    (s=.vertical n i hi ∧ u=(Segment.vertical n i hi).start) ∨
      ∃ r, n=3*r+1 ∧ s=.bridge r ∧
       ((i=0 ∧ u=(Segment.bridge r).stop) ∨ (i=testSide r ∧ u=(Segment.bridge r).start)) := by
  cases s with
  | vertical k j hj =>
    rcases hs with ⟨ht,hu'⟩|⟨ht,hu'⟩
    · have hlevel := congrArg (fun t : Terminal=>t.val.1) ht
      simp [Segment.start,term] at hlevel
      rw [←hu'] at hu
      simp [Segment.stop,term] at hu
      omega
    · have ht' := congrArg Subtype.val ht
      simp [Segment.stop,term] at ht'
      obtain ⟨hk,hj'⟩ := ht'
      have hk' : k=n := by omega
      subst k
      subst j
      exact Or.inl ⟨rfl,hu'.symm⟩
  | bridge r =>
    right
    refine ⟨r,?_,rfl,?_⟩
    · rcases hs with ⟨ht,_⟩|⟨ht,_⟩ <;>
        have hh := congrArg (fun t : Terminal=>t.val.1) ht <;>
        simp [Segment.start,Segment.stop,term,mainTerm] at hh <;> omega
    · rcases hs with ⟨ht,hu'⟩|⟨ht,hu'⟩
      · have hh := congrArg (fun t : Terminal=>t.val.2) ht
        simp [Segment.start,term,mainTerm] at hh
        exact Or.inl ⟨hh.symm,hu'.symm⟩
      · have hh := congrArg (fun t : Terminal=>t.val.2) ht
        simp [Segment.stop,term] at hh
        exact Or.inr ⟨hh.symm,hu'.symm⟩

/-- With the next layer good, actual terminal infection came either
from its own vertical path or the single test bridge, never the future. -/
theorem isolated_origin {n i : ℕ} (hn : N≤n) (hi : i≤active (n+1))
    {D : ℝ} (hg : T.GoodTime (n+1) D) :
    (T.time (term (n+1) i hi)=T.direct n i hi ∧
      T.color (term (n+1) i hi)=T.color (Segment.vertical n i hi).start) ∨
      ∃ r, n=3*r+1 ∧
        ((i=0 ∧ T.color (term (n+1) i hi)=T.color (Segment.bridge r).stop ∧
          T.time (term (n+1) i hi)=T.time (Segment.bridge r).stop+
            T.raw (.bridge r)/rate lam (T.color (Segment.bridge r).stop)) ∨
        (i=testSide r ∧ T.color (term (n+1) i hi)=T.color (Segment.bridge r).start ∧
          T.time (term (n+1) i hi)=T.time (Segment.bridge r).start+
            T.raw (.bridge r)/rate lam (T.color (Segment.bridge r).start))) := by
  let t := term (n+1) i hi
  obtain ⟨s,u,hs,hc,ht⟩ := T.predecessor t (by change N<n+1; omega)
  have hlt : T.time u<T.time t := by
    rw [ht]
    exact lt_add_of_pos_right _ (div_pos (T.raw_pos _) (rate_pos T.lam_ge _))
  have hu : u.val.1≤n+1 := by
    by_contra! h
    exact lt_asymm hlt (T.future_later (by omega) hg (show t.val.1≤n+1 from le_rfl) h)
  rcases incoming_only hi hs hu with ⟨he,hu'⟩|⟨r,hr,he,hcase⟩
  · left
    subst s
    subst u
    exact ⟨ht,hc⟩
  · right
    subst s
    refine ⟨r,hr,?_⟩
    rcases hcase with ⟨he,hu'⟩|⟨he,hu'⟩ <;> subst u
    · exact Or.inl ⟨he,hc,ht⟩
    · exact Or.inr ⟨he,hc,ht⟩

#print axioms DH.TerminalModel.first_high_bound
#print axioms DH.TerminalModel.future_later
#print axioms DH.TerminalModel.isolated_origin
end TerminalModel
end DH
