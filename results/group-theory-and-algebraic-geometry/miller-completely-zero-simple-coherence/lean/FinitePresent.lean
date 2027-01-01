import Normalize
import Mathlib.Data.Fintype.Prod

namespace Miller
universe u v
variable {M : Type u} [Monoid M] {n : ℕ}

@[simp] theorem free_act {ι : Type v} (i : ι) (a t : M) :
    @RAct.act M (ι×M) _ (freeAct ι) (i,a) t=(i,a*t) := rfl

/-- A finitely generated subact of a finite free act has a finite
presentation for our Rees row model. Generators may overlap: a finite
relation records any orbit containment, plus pair relations for coincident
zero points. This avoids having to choose a disjoint list of rows. -/
theorem fp_comp_of_fg (S : Shape M) (F : Comp M n) (hF : FGenerated M F) :
    FP M F := by
  classical
  obtain ⟨k,g,hg⟩ := hF
  choose e he ht hs using fun i : Fin k => S.idempotent_gen (value (g i))
  choose t ht' using ht
  choose s hs' using hs
  let a : Fin k→F := fun i=>g i⋆t i
  have ha (i : Fin k) : value (a i)=e i := ht' i
  have hab (i : Fin k) : a i⋆s i=g i := comp_ext (by simp [a]) (by rw [value_act,ha,hs'])
  let f : Fin k×M→F := fun p=>a p.1⋆p.2
  have hf : Hom (M:=M) f := by
    rintro ⟨i,m⟩ q
    change a i⋆(m*q)=(a i⋆m)⋆q
    exact (act_mul _ _ _).symm
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨i,m,hm⟩ := hg x
    refine ⟨(i,s i*m),?_⟩
    change a i⋆(s i*m)=x
    rw [←act_mul,hab,hm]
  let r1 : Fin k→(Fin k×M)×(Fin k×M) := fun i=>((i,1),(i,e i))
  let r2 : Fin k×Fin k→(Fin k×M)×(Fin k×M) := fun p=>
    if h : ∃ t : M,a p.2⋆t=a p.1 then ((p.1,1),(p.2,Classical.choose h))
    else ((p.1,1),(p.1,1))
  let r3 : Fin k×Fin k→(Fin k×M)×(Fin k×M) := fun p=>
    if a p.1⋆S.zero=a p.2⋆S.zero then ((p.1,S.zero),(p.2,S.zero))
    else ((p.1,S.zero),(p.1,S.zero))
  let R := Set.range r1 ∪ Set.range r2 ∪ Set.range r3
  have hR : R.Finite := ((Set.finite_range r1).union (Set.finite_range r2)).union
      (Set.finite_range r3)
  have he_sound (i : Fin k) : a i⋆e i=a i := comp_ext (by simp) (by rw [value_act,ha,he])
  have sound : ∀ p q,(p,q)∈R → f p=f q := by
    intro p q hh
    rcases hh with hh|hh
    · rcases hh with hh|hh
      · obtain ⟨i,hi⟩ := hh
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hi
        change a i⋆1=a i⋆e i
        rw [act_one,he_sound]
      · obtain ⟨⟨i,j⟩,hp⟩ := hh
        by_cases H : ∃ t : M,a j⋆t=a i
        · have H' : ((i,(1:M)),(j,Classical.choose H))=(p,q) := by
            simpa [r2,H] using hp
          obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp H'
          change a i⋆1=a j⋆Classical.choose H
          rw [act_one,Classical.choose_spec H]
        · have H' : ((i,(1:M)),(i,(1:M)))=(p,q) := by
            simpa [r2,H] using hp
          obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp H'
          rfl
    · obtain ⟨⟨i,j⟩,hp⟩ := hh
      by_cases H : a i⋆S.zero=a j⋆S.zero
      · have H' : ((i,S.zero),(j,S.zero))=(p,q) := by simpa [r3,H] using hp
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp H'
        exact H
      · have H' : ((i,S.zero),(i,S.zero))=(p,q) := by simpa [r3,H] using hp
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp H'
        rfl
  have rel_same (i : Fin k) (m l : M) (h : a i⋆m=a i⋆l) :
      Gen (M:=M) R (i,m) (i,l) := by
    have H : Gen (M:=M) R (i,1) (i,e i) := gen_rel (Or.inl (Or.inl ⟨i,rfl⟩))
    have hm := gen_act H m
    have hl := gen_act H l
    simp only [free_act,one_mul] at hm hl
    have He : e i*m=e i*l := by
      have hh := congrArg (fun x : F=>value x) h
      simpa [ha] using hh
    rw [He] at hm
    exact gen_trans hm (gen_symm hl)
  have rel_contain (i j : Fin k) (m l : M) (hw : a i⋆m=a j⋆l)
      (H : ∃ t : M,a j⋆t=a i) : Gen (M:=M) R (i,m) (j,l) := by
    have H' : Gen (M:=M) R (i,1) (j,Classical.choose H) :=
      gen_rel (Or.inl (Or.inr ⟨(i,j),by simp [r2,H]⟩))
    have Hm := gen_act H' m
    simp only [free_act,one_mul] at Hm
    have heq : a j⋆(Classical.choose H*m)=a j⋆l := by
      rw [←act_mul,Classical.choose_spec H,hw]
    exact gen_trans Hm (rel_same j _ _ heq)
  refine ⟨k,R,f,hR,hf,hfs,?_⟩
  rintro ⟨i,m⟩ ⟨j,l⟩
  constructor
  · intro h
    change a i⋆m=a j⋆l at h
    by_cases hz : value (a i⋆m)=S.zero
    · have hzi : a i⋆m=a i⋆S.zero := comp_ext (by simp)
        (by rw [hz,value_act,S.mul_zero])
      have hzj : a j⋆l=a j⋆S.zero := comp_ext (by simp)
        (by rw [← h,hz,value_act,S.mul_zero])
      have hz0 : a i⋆S.zero=a j⋆S.zero := hzi.symm.trans (h.trans hzj)
      have hr : Gen (M:=M) R (i,S.zero) (j,S.zero) :=
        gen_rel (Or.inr ⟨(i,j),by simp [r3,hz0]⟩)
      exact gen_trans (rel_same i m _ hzi) (gen_trans hr (gen_symm (rel_same j l _ hzj)))
    · by_cases ht : top S (a i)
      · have hi : idx (a i)=idx (a j) := by
          have HH := congrArg (fun x : F=>idx x) h
          simpa using HH
        have hgen : a i⋆value (a j)=a j :=
          comp_ext (by simpa using hi) (by rw [value_act,ht.2,one_mul])
        exact gen_symm (rel_contain j i l m h.symm ⟨_,hgen⟩)
      · have hnz : value (a i)*m≠S.zero := by simpa using hz
        obtain ⟨c,hc⟩ := S.reverse _ m ht hnz
        have hback : (a i⋆m)⋆c=a i := comp_ext (by simp)
          (by simp only [value_act]; exact hc)
        have hback' : a j⋆(l*c)=a i := by rw [←act_mul,←h,hback]
        exact rel_contain i j m l h ⟨l*c,hback'⟩
  · intro h
    exact gen_sound h f hf sound

end Miller
