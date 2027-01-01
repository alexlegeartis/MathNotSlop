import Base
namespace FA
open Letter

theorem pair_ext {p q : Pair} (hx : x p=x q) (hy : y p=y q) : p=q :=
  Prod.ext (Subtype.ext hx) (Subtype.ext hy)

theorem component_sameLength {u v w : Word} {p q : Pair}
    (h : component u v w p=component u v w q) (hl : (x p).length=(x q).length) : p=q := by
  have E := congrArg List.length h
  simp only [component,componentWord,List.length_append] at E
  have hylen : (y p).length=(y q).length := by omega
  have hy : y p=y q := List.append_inj_right' h hylen
  have h' := h
  simp only [component,componentWord,List.append_assoc] at h'
  exact pair_ext (List.append_inj_left h' hl) hy

theorem component_front {u v w : Word} (p : Pair) : ∃ t, component u v w p=x p++t := by
  simp only [component,componentWord,List.append_assoc]
  exact ⟨_,rfl⟩

/-- Two distinct representations have different first-entry lengths. -/
theorem first_lengths_ne {u v w : Word} {p q : Pair}
    (h : component u v w p=component u v w q) (hn : p≠q) :
    (x p).length≠(x q).length := fun hl=>hn (component_sameLength h hl)

theorem alpha_advance (hMS : MSShape) {p q : Pair}
    (he : alpha p=alpha q) (hl : (x p).length<(x q).length) :
    ∃ t : Word, x q=x p++D0++t := by
  obtain ⟨nu,mu,zeta,eta,i,j,hζ,hη,eζ,eη,hxp,hyp,hxq,hyq⟩ :=
    hMS u0 v0 w0 alpha_hyp p q he hl
  refine ⟨nu,?_⟩
  rw [hxp,hxq,D0]
  simp only [List.append_assoc]

theorem shape_starts {u v w : Word} {p q : Pair} (h : A1Form u v w p q) :
    (∃ t, x p=w++t) ∧ (∃ t, x q=w++t) := by
  obtain ⟨nu,mu,zeta,eta,i,j,hζ,hη,eζ,eη,hxp,hyp,hxq,hyq⟩ := h
  rw [hxp,hxq]
  simp only [List.append_assoc]
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- Every doubly represented beta output begins with c, by the published A1 form. -/
theorem beta_double_head (hMS : MSShape) {p q : Pair} (he : beta p=beta q) (hn : p≠q) :
    ∃ t, beta p=c::t := by
  have hl := first_lengths_ne (u:=[a]) (v:=[b]) (w:=[c]) he hn
  have hxp : ∃ t, x p=[c]++t := by
    rcases lt_or_gt_of_ne hl with hlt|hlt
    · exact (shape_starts (hMS [a] [b] [c] beta_hyp p q he hlt)).1
    · exact (shape_starts (hMS [a] [b] [c] beta_hyp q p he.symm hlt)).2
  obtain ⟨t,ht⟩ := hxp
  obtain ⟨s,hs⟩ := component_front (u:=[a]) (v:=[b]) (w:=[c]) p
  refine ⟨t++s,?_⟩
  change component [a] [b] [c] p=c::(t++s)
  rw [hs,ht]; rfl

theorem beta_unique_a (hMS : MSShape) {p q : Pair} {t : Word}
    (hp : beta p=a::t) (hq : beta q=a::t) : p=q := by
  by_contra hn
  obtain ⟨s,hs⟩ := beta_double_head hMS (hp.trans hq.symm) hn
  rw [hp] at hs
  exact Letter.noConfusion (List.cons.inj hs).1

/-- The wrapper works over any alphabet with distinct separators. -/
def joinWord {A : Type*} (a b : A) (u v : List A) : List A :=
  (u++[a]++v)++(u++[b]++v)

theorem separator_at {A : Type*} (a : A) (u v : List A) :
    (u++[a]++v)[u.length]?=some a := by
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem sep_length_le {A : Type*} {a b : A} (hab : a≠b)
    {u v u' v' : List A} (ha : u++[a]++v=u'++[a]++v')
    (hb : u++[b]++v=u'++[b]++v') : u'.length≤u.length := by
  by_contra hn
  have hl : u.length<u'.length := by omega
  have Ha := congrArg (fun w : List A=>w[u.length]?) ha
  have Hb := congrArg (fun w : List A=>w[u.length]?) hb
  rw [separator_at,List.append_assoc,List.getElem?_append_left hl] at Ha Hb
  exact hab (Option.some.inj (Ha.trans Hb.symm))

theorem join_injective {A : Type*} {a b : A} (hab : a≠b)
    {u v u' v' : List A} (he : joinWord a b u v=joinWord a b u' v') :
    u=u' ∧ v=v' := by
  have H := congrArg List.length he
  simp only [joinWord,List.length_append,List.length_cons,List.length_nil] at H
  have hlen : (u++[a]++v).length=(u'++[a]++v').length := by
    simp only [List.length_append,List.length_cons,List.length_nil]; omega
  obtain ⟨ha,hb⟩ := List.append_inj he hlen
  have hu : u.length=u'.length := le_antisymm (sep_length_le hab ha.symm hb.symm) (sep_length_le hab ha hb)
  have ha' := ha
  simp only [List.append_assoc] at ha'
  have eu : u=u' := List.append_inj_left ha' hu
  subst u'
  exact ⟨rfl,List.append_cancel_left (List.append_cancel_left ha')⟩

/-- Recursive injective packing of a nonempty tuple, written using a distinguished first word
and an indexed vector of tails.  r=0 is the identity. -/
def pack {A : Type*} (a b : A) : (r : ℕ) → List A → (Fin r→List A) → List A
  | 0,u,_ => u
  | r+1,u,v => joinWord a b u (pack a b r (v 0) (fun i=>v i.succ))

theorem pack_injective {A : Type*} {a b : A} (hab : a≠b) (r : ℕ)
    {u u' : List A} {v v' : Fin r→List A} (he : pack a b r u v=pack a b r u' v') :
    u=u' ∧ v=v' := by
  induction r generalizing u u' with
  | zero =>
    exact ⟨he,funext fun i=>Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨h0,h1⟩ := join_injective hab he
    obtain ⟨h00,h11⟩ := ih h1
    refine ⟨h0,?_⟩
    funext i
    exact Fin.cases h00 (fun j=>congrFun h11 j) i
end FA
