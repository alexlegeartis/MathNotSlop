import ChordWidth
import Mathlib.Topology.Maps.Proper.Basic
open Set
noncomputable section
namespace Soifer

namespace ChordSearch
variable {K : Set Pt} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem project {S : Set Y} (hS : IsCompact S) {P : X → Y → Prop}
    (hP : IsClosed {z : X × Y | P z.1 z.2}) :
    IsClosed {x | ∃ y ∈ S, P x y} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have h := hP.preimage (show Continuous (fun z : X × S => (z.1,(z.2 : Y))) by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    exact ⟨(x,⟨y,hy⟩),e,rfl⟩
  · rintro ⟨⟨_,⟨y,hy⟩⟩,e,rfl⟩
    exact ⟨y,hy,e⟩

private theorem both {P Q : X → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) :
    IsClosed {x | P x ∧ Q x} := hP.inter hQ

private theorem allClosed {I : Type*} {P : X → I → Prop}
    (hP : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact isClosed_iInter hP

private theorem closedCh (H : Body K) {u a : X → Pt} {t : X → ℝ}
    (hu : Continuous u) (ht : Continuous t) (ha : Continuous a) :
    IsClosed {x | Ch K (u x) (t x) (a x)} :=
  (H.compact.isClosed.preimage ha).inter (H.compact.isClosed.preimage (ha.add (ht.smul hu)))

private theorem openCh (K : Set Pt) {u a : X → Pt} {t : X → ℝ}
    (hu : Continuous u) (ht : Continuous t) (ha : Continuous a) :
    IsOpen {x | Ch (interior K) (u x) (t x) (a x)} :=
  (isOpen_interior.preimage ha).inter (isOpen_interior.preimage (ha.add (ht.smul hu)))

private theorem closedOuter (H : Body K) {u a b : X → Pt} {t : X → ℝ}
    (hu : Continuous u) (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {x | Outer K (u x) (t x) (a x) (b x)} := by
  refine both (closedCh H hu ht ha) (both (closedCh H hu ht hb) (allClosed ?_))
  intro p
  simp_rw [imp_iff_not_or]
  rw [ofPred_or]
  exact (openCh K hu ht (continuous_const (y := p))).isClosed_compl.union
    ((isClosed_le (cont_det hu ha) (cont_det hu continuous_const)).inter
      (isClosed_le (cont_det hu continuous_const) (cont_det hu hb)))

private theorem closedShort (K : Set Pt) {u a b : X → Pt} {t : X → ℝ}
    (hu : Continuous u) (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {x | Short K (u x) (t x) (a x) (b x)} := by
  refine allClosed fun r => ?_
  exact (openCh K hu ((continuous_const (y := (2:ℝ))).mul ht)
    ((cont_mid ha hb).add ((continuous_const (y := r)).smul hu))).isClosed_compl

private theorem closedTriple (H : Body K) {u a b c : X → Pt} {t : X → ℝ}
    (hu : Continuous u) (ht : Continuous t) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    IsClosed {x | Triple K (u x) (t x) (a x) (b x) (c x)} :=
  both (closedOuter H hu ht ha hb) (both (closedShort K hu ht ha hb)
    (both (closedCh H hu (continuous_const.mul ht) hc)
      (isClosed_eq (cont_det hu hc) (cont_det hu (cont_mid ha hb)))))

private theorem extreme (H : Body K) (u : Pt) (t : ℝ) (hn : ∃ p, Ch K u t p) :
    ∃ a b, Outer K u t a b := by
  have cs : IsCompact {p | Ch K u t p} := H.compact.inter_right
    (H.compact.isClosed.preimage (continuous_id.add continuous_const))
  have f : Continuous (fun p => det u p) := cont_det continuous_const continuous_id
  obtain ⟨a,ha,hmin⟩ := cs.exists_isMinOn hn f.continuousOn
  obtain ⟨b,hb,hmax⟩ := cs.exists_isMaxOn hn f.continuousOn
  refine ⟨a,b,ha,hb,fun p hp => ?_⟩
  have h : Ch K u t p := ⟨interior_subset hp.1, interior_subset hp.2⟩
  exact ⟨hmin h,hmax h⟩

/-- The first intermediate value argument, on the length of a chord.
The two closed conditions allow overlap precisely at the required width. -/
private theorem fixed (H : Body K) (u : Pt) (R : ℝ) (hR : 0 < R)
    (bound : ∀ p, ¬Ch K u R p) :
    ∃ t ∈ Icc (0:ℝ) R, ∃ a b c, Triple K u t a b c := by
  let A := {t : ℝ | ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K,
    Outer K u t a b ∧ Ch K u (2*t) c ∧ det u c = det u (mid a b)}
  let B := {t : ℝ | (∀ p, ¬Ch (interior K) u t p) ∨
    ∃ a ∈ K, ∃ b ∈ K, Outer K u t a b ∧ Short K u t a b}
  have clA : IsClosed A := by
    unfold A
    refine project H.compact (project H.compact (project H.compact
      (both (closedOuter H ?_ ?_ ?_ ?_) (both (closedCh H ?_ ?_ ?_) (isClosed_eq ?_ ?_))))) <;>
      fun_prop
  have clB : IsClosed B := by
    unfold B
    rw [ofPred_or]
    refine IsClosed.union (allClosed ?_) (project H.compact (project H.compact
      (both (closedOuter H ?_ ?_ ?_ ?_) (closedShort K ?_ ?_ ?_ ?_))))
    · intro p
      exact (openCh K (continuous_const (y := u)) continuous_id
        (continuous_const (y := p))).isClosed_compl
    all_goals fun_prop
  have cover : Icc (0:ℝ) R ⊆ A ∪ B := by
    intro t _
    by_cases e : ∃ p, Ch (interior K) u t p
    · obtain ⟨p,hp⟩ := e
      obtain ⟨a,b,hab⟩ := extreme H u t ⟨p,interior_subset hp.1,interior_subset hp.2⟩
      by_cases ex : Short K u t a b
      · exact .inr (.inr ⟨a,hab.1.1,b,hab.2.1.1,hab,ex⟩)
      unfold Short at ex
      push Not at ex
      obtain ⟨r,h⟩ := ex
      exact .inl ⟨a,hab.1.1,b,hab.2.1.1,_,interior_subset h.1,hab,
        ⟨interior_subset h.1,interior_subset h.2⟩,height_move _ _ _⟩
    · exact .inr (.inl (not_exists.mp e))
  have h0 : 0 ∈ A := by
    obtain ⟨z,hz⟩ := H.full
    obtain ⟨a,b,h⟩ := extreme H u 0 ⟨z,interior_subset hz,by simpa using interior_subset hz⟩
    have m : mid a b ∈ K := H.convex h.1.1 h.2.1.1
      (by norm_num : (0:ℝ) ≤ 1-1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by ring)
    exact ⟨a,h.1.1,b,h.2.1.1,mid a b,m,h,by simp [Ch,m],rfl⟩
  have h1 : R ∈ B := .inl (fun p hp =>
    bound p ⟨interior_subset hp.1, interior_subset hp.2⟩)
  obtain ⟨t,ht,⟨a,_,b,_,c,_,h,hc,he⟩,hB⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc A B clA clB cover
      ⟨0,⟨le_rfl,hR.le⟩,h0⟩ ⟨R,⟨hR.le,le_rfl⟩,h1⟩
  have inner := inner_of_double H hc
  rcases hB with no|⟨a',_,b',_,h',short⟩
  · exact False.elim (no _ inner.choose_spec)
  obtain ⟨ha,hb⟩ := h.same h' H inner
  exact ⟨t,ht,a',b',c,h',short,hc,by rw [he,height_mid,height_mid,ha,hb]⟩

private def dir (x : ℝ) : Pt := (x,1-|x|)
private lemma dir_ne (x : ℝ) : dir x ≠ 0 := by
  simp [dir,Prod.ext_iff]
  intro h; simp [h]
@[fun_prop] private lemma dir_cont : Continuous dir := by unfold dir; fun_prop

private theorem uniform (H : Body K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, ∀ p, ¬Ch K (dir x) R p := by
  let f : Pt → ℝ := fun p => |p.1| + |p.2|
  obtain ⟨p,hp,hmax⟩ := H.compact.exists_isMaxOn (H.full.mono interior_subset)
    (show Continuous f by unfold f; fun_prop).continuousOn
  let R := 4*f p + 1
  refine ⟨R, by unfold R f; positivity, ?_⟩
  intro x q h
  have hq := hmax h.1
  have hq' := hmax h.2
  simp only [mem_ofPred_eq,f,dir,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hq hq'
  have e : R = 4*(|p.1|+|p.2|)+1 := rfl
  have b1 := le_abs_self (q.1 + R*x)
  have b2 := neg_le_abs (q.1 + R*x)
  have b3 := le_abs_self (q.2 + R*(1-|x|))
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at b3 hq'
    linarith [neg_le_abs q.1,neg_le_abs q.2,abs_nonneg p.1,abs_nonneg p.2]
  · rw [abs_of_nonpos hx] at b3 hq'
    linarith [le_abs_self q.1,neg_le_abs q.2,abs_nonneg p.1,abs_nonneg p.2]

theorem balanced (H : Body K) :
    ∃ (u : Pt) (t : ℝ) (a b c : Pt), u ≠ 0 ∧ 0 ≤ t ∧
      Triple K u t a b c ∧ mid a b = c + (t/2) • u := by
  obtain ⟨R,hR,bound⟩ := uniform H
  let S := fun (k : ℝ) => {x | ∃ t ∈ Icc (0:ℝ) R, ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K,
    Triple K (dir x) t a b c ∧ 0 ≤ k * shift (dir x) a b c t}
  have cl (k : ℝ) : IsClosed (S k) := by
    have cd := dir_cont
    unfold S
    refine project isCompact_Icc (project H.compact (project H.compact (project H.compact
      (both (closedTriple H ?_ ?_ ?_ ?_ ?_) (isClosed_le ?_ ?_))))) <;>
      (try unfold shift) <;> fun_prop
  have cover : Icc (-1:ℝ) 1 ⊆ S (-1) ∪ S 1 := by
    intro x _
    obtain ⟨t,ht,a,b,c,Ht⟩ := fixed H (dir x) R hR (bound x)
    rcases le_total 0 (shift (dir x) a b c t) with h|h
    · exact .inr ⟨t,ht,a,Ht.1.1.1,b,Ht.1.2.1.1,c,Ht.2.2.1.1,Ht,by simpa using h⟩
    · exact .inl ⟨t,ht,a,Ht.1.1.1,b,Ht.1.2.1.1,c,Ht.2.2.1.1,Ht,by simpa using h⟩
  have nonempty (k : ℝ) : (Icc (-1:ℝ) 1 ∩ S k).Nonempty := by
    obtain ⟨t,ht,a,b,c,Ht⟩ := fixed H (dir 1) R hR (bound 1)
    rcases le_total 0 (k*shift (dir 1) a b c t) with h|h
    · exact ⟨1,by norm_num,t,ht,a,Ht.1.1.1,b,Ht.1.2.1.1,c,Ht.2.2.1.1,Ht,h⟩
    have rev := Ht.turn (dir_ne 1)
    have e : dir (-1) = -dir 1 := by ext <;> norm_num [dir]
    refine ⟨-1,by norm_num,t,ht,_,rev.1.1.1,_,rev.1.2.1.1,_,rev.2.2.1.1,by rw [e]; exact rev,?_⟩
    rw [e,shift_turn,mul_neg]; linarith
  obtain ⟨x,_,⟨t,ht,a,_,b,_,c,_,h,ha⟩,s,hs,d,_,e,_,f,_,g,hb⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ (cl (-1)) (cl 1) cover
      (nonempty _) (nonempty _)
  obtain ⟨p,q,r,h',h''⟩ := h.balance g H (dir_ne x) ht.1 hs.1
    (by simpa using ha) (by simpa using hb)
  exact ⟨_,_,_,_,_,dir_ne x,ht.1,h',h''⟩
end ChordSearch
end Soifer
