import Inscription
noncomputable section
open Set
namespace Soifer
variable {K : Set Pt}

def undo (o u v p : Pt) : Pt :=
  (det (p-o) v / det u v, det u (p-o) / det u v)

theorem undo_right {o u v : Pt} (h : det u v ≠ 0) (p : Pt) :
    place o u v (undo o u v p) = p := by
  ext <;> simp [undo,place] <;> field_simp [h] <;> simp [det] <;> ring

theorem undo_left {o u v : Pt} (h : det u v ≠ 0) (p : Pt) :
    undo o u v (place o u v p) = p := by
  ext <;> simp [undo,place] <;> field_simp [h] <;> simp [det] <;> ring

theorem Body.pull (H : Body K) {o u v : Pt} (h : det u v ≠ 0) :
    Body (place o u v ⁻¹' K) := by
  constructor
  · have e : place o u v ⁻¹' K = undo o u v '' K := by
      ext p
      constructor
      · exact fun hp => ⟨_,hp,undo_left h _⟩
      · rintro ⟨x,hx,rfl⟩; rwa [mem_preimage,undo_right h]
    rw [e]
    apply H.compact.image
    unfold undo
    fun_prop
  · intro a ha b hb s t hs ht e
    rw [mem_preimage]
    have he : place o u v (s • a + t • b) = s • place o u v a + t • place o u v b := by
      ext <;> simp [place]
      · linear_combination -o.1 * e
      · linear_combination -o.2 * e
    rw [he]
    exact H.convex ha hb hs ht e
  · obtain ⟨p,hp⟩ := H.full
    exact ⟨undo o u v p, interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (cont_place o u v)) (by rwa [mem_preimage,undo_right h])⟩

def Touch (K : Set Pt) (p : Pt) := p ∈ K ∧ p ∉ interior K

theorem touch_pull {o u v p : Pt} (h : det u v ≠ 0)
    (hp : Touch K (place o u v p)) : Touch (place o u v ⁻¹' K) p := by
  refine ⟨hp.1,fun e => hp.2 ?_⟩
  have f : Continuous (undo o u v) := by unfold undo; fun_prop
  have sub : undo o u v ⁻¹' interior (place o u v ⁻¹' K) ⊆ K := by
    intro q hq
    have hq' : undo o u v q ∈ place o u v ⁻¹' K := interior_subset hq
    rwa [mem_preimage,undo_right h] at hq'
  exact interior_maximal sub (isOpen_interior.preimage f) (by rwa [mem_preimage,undo_left h])

structure Hex (K : Set Pt) : Prop extends Body K where
  a : Touch K (1,0)
  b : Touch K (0,1)
  c : Touch K (-1,1)
  d : Touch K (-1,0)
  e : Touch K (0,-1)
  f : Touch K (1,-1)

/-- Besicovitch's lemma, including contact with the boundary at all six vertices. -/
theorem inscribe (H : Body K) :
    ∃ o u v : Pt, 0 < det u v ∧ Hex (place o u v ⁻¹' K) := by
  obtain ⟨u,t,a,b,c,hu,ht,h,hm⟩ := ChordSearch.balanced H
  obtain ⟨z,hz⟩ := inner_of_double H h.2.2.1
  have ord := h.1.strict hu hz
  have pos := h.positive H hu ht
  have hd : 0 < det (t • u) (b-c) := by
    have he : det (t • u) (b-c) = t*(det u b-det u c) := by simp [det]; ring
    rw [he,h.2.2.2,height_mid]
    exact mul_pos pos (by linarith [ord.1,ord.2])
  obtain ⟨a0,a1⟩ := endpoints H h.1.1 (fun q hq => (h.1.strict hu hq).1.ne')
  obtain ⟨b0,b1⟩ := endpoints H h.1.2.1 (fun q hq => (h.1.strict hu hq).2.ne)
  obtain ⟨c0,c1⟩ := endpoints H h.2.2.1 (fun q hq he =>
    h.2.1.excludes hu hq (he.trans h.2.2.2))
  let o := c + t • u
  have eq : o - (b-c) = a := by
    have ex := congrArg Prod.fst hm
    have ey := congrArg Prod.snd hm
    ext <;> simp [o,mid,mix] at ex ey ⊢ <;> linarith
  refine ⟨o,_,_,hd, H.pull hd.ne', ?_,?_,?_,?_,?_,?_⟩
  · apply touch_pull hd.ne'
    rw [show place o (t • u) (b-c) (1,0) = c+(2*t) • u by ext <;> simp [place,o] <;> ring]
    exact ⟨h.2.2.1.2,c1⟩
  · apply touch_pull hd.ne'
    rw [show place o (t • u) (b-c) (0,1) = b+t • u by ext <;> simp [place,o] <;> ring]
    exact ⟨h.1.2.1.2,b1⟩
  · apply touch_pull hd.ne'
    rw [show place o (t • u) (b-c) (-1,1) = b by ext <;> simp [place,o]]
    exact ⟨h.1.2.1.1,b0⟩
  · apply touch_pull hd.ne'
    rw [show place o (t • u) (b-c) (-1,0) = c by ext <;> simp [place,o]]
    exact ⟨h.2.2.1.1,c0⟩
  · apply touch_pull hd.ne'
    rw [show place o (t • u) (b-c) (0,-1) = a by rw [← eq]; ext <;> simp [place] <;> ring]
    exact ⟨h.1.1.1,a0⟩
  · apply touch_pull hd.ne'
    rw [show place o (t • u) (b-c) (1,-1) = a+t • u by rw [← eq]; ext <;> simp [place] <;> ring]
    exact ⟨h.1.1.2,a1⟩

def R (p : Pt) : Pt := (-p.2,p.1+p.2)
def turn (K : Set Pt) := R ⁻¹' K
lemma R_eq : R = place 0 (0,1) (-1,1) := by funext p; ext <;> simp [R,place]
lemma R_six (p : Pt) : R (R (R (R (R (R p))))) = p := by
  ext <;> simp [R]
lemma turn_six (K : Set Pt) : turn (turn (turn (turn (turn (turn K))))) = K := by
  ext p; change R (R (R (R (R (R p))))) ∈ K ↔ p ∈ K
  rw [R_six]
lemma brR (a b c : Pt) : br (R a) (R b) (R c) = br a b c := by
  rw [R_eq,br_place]; norm_num [det]
lemma Hex.next (H : Hex K) : Hex (turn K) := by
  have h : det (0,1) (-1,1) ≠ 0 := by norm_num [det]
  have ht (p : Pt) (hp : Touch K (R p)) : Touch (turn K) p := by
    unfold turn; rw [R_eq] at hp ⊢; exact touch_pull h hp
  refine ⟨?_, ht _ ?_,ht _ ?_,ht _ ?_,ht _ ?_,ht _ ?_,ht _ ?_⟩
  · rw [turn,R_eq]; exact H.toBody.pull h
  · simpa [R] using H.b
  · simpa [R] using H.c
  · simpa [R] using H.d
  · simpa [R] using H.e
  · simpa [R] using H.f
  · simpa [R] using H.a

end Soifer
