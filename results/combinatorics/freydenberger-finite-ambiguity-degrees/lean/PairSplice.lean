import PairCuts
import Words
namespace FA
open List

theorem component_form (u v w : Word) (p : Pair) :
    component u v w p=x p++Uword u v++x p++Vword u v w++y p++Dword u v w++y p := by
  simp only [component,componentWord,Uword,Vword,Dword,List.append_assoc]

theorem component_prefix (u v w : Word) (p : Pair) : x p <+: component u v w p := by
  rw [component_form]
  simp [List.append_assoc]

theorem component_suffix (u v w : Word) (p : Pair) : y p <:+ component u v w p := by
  rw [component_form]
  exact List.suffix_append _ _

/-- Cancel the common outside entries in an ordered collision. -/
theorem ordered_shifts {u v w : Word} {p q : Pair}
    (E : component u v w p=component u v w q) (hl : (x p).length<(x q).length) :
    ∃ t s : Word,
      x q=x p++t ∧ y p=s++y q ∧ 0<t.length ∧ t.length=s.length ∧
      Uword u v++x p++Vword u v w++s++y q++Dword u v w++s =
        t++Uword u v++x p++t++Vword u v w++y q++Dword u v w := by
  have H := congrArg List.length E
  simp only [component,componentWord,List.length_append] at H
  have hyl : (y q).length<(y p).length := by omega
  have hxqp : x q <+: component u v w p := by rw [E]; exact component_prefix _ _ _ _
  have hx := List.prefix_of_prefix_length_le (component_prefix u v w p) hxqp hl.le
  obtain ⟨t,ht⟩ := hx
  have hypq : y p <:+ component u v w q := by rw [←E]; exact component_suffix _ _ _ _
  have hy := List.suffix_of_suffix_length_le (component_suffix u v w q) hypq hyl.le
  obtain ⟨s,hs⟩ := hy
  have htL := congrArg List.length ht
  have hsL := congrArg List.length hs
  simp only [List.length_append] at htL hsL
  refine ⟨t,s,ht.symm,hs.symm,by omega,by omega,?_⟩
  let L := Uword u v++x p++Vword u v w++s++y q++Dword u v w++s
  let R := t++Uword u v++x p++t++Vword u v w++y q++Dword u v w
  have H0 : x p++(L++y q)=x p++(R++y q) := by
    simpa only [component_form,←ht,←hs,L,R,List.append_assoc] using E
  exact List.append_cancel_right (List.append_cancel_left H0)

/-- Obtaining the common prefix and suffix cuts from the remaining equation. -/
theorem shift_cuts {U D V X Y t s : Word}
    (E : U++X++V++s++Y++D++s=t++U++X++t++V++Y++D) :
    (∃ h : Word,U++h=t++U) ∧ (∃ h : Word,D++s=h++D) := by
  let L := U++X++V++s++Y++D++s
  let R := t++U++X++t++V++Y++D
  have E' : L=R := E
  have hU : U <+: L := ⟨X++V++s++Y++D++s,by simp only [L,List.append_assoc]⟩
  have htU : t++U <+: R := ⟨X++t++V++Y++D,by simp only [R,List.append_assoc]⟩
  have htU' : t++U <+: L := by rw [E']; exact htU
  have hpre := List.prefix_of_prefix_length_le hU htU' (by simp)
  have hDs : D++s <:+ L := ⟨U++X++V++s++Y,by simp only [L,List.append_assoc]⟩
  have hD : D <:+ R := List.suffix_append _ _
  have hD' : D <:+ L := by rw [E']; exact hD
  obtain ⟨g,hg⟩ := hpre
  obtain ⟨h,hh⟩ := List.suffix_of_suffix_length_le hD' hDs (by simp)
  exact ⟨⟨g,hg⟩,⟨h,hh.symm⟩⟩

/-- After the gap estimate, two further equal-length cancellations yield the
short pair normal form. No periodicity or full Lyndon classification is needed. -/
theorem pair_form {u v w : Word} (M : MSHyp u v w) {p q : Pair}
    (E : component u v w p=component u v w q) (hl : (x p).length<(x q).length) :
    ∃ z nu mu : Word,
      x p=w++z ∧ x q=x p++Dword u v w++nu ∧ y p=mu++Dword u v w++y q ∧
      nu.length=mu.length ∧
      z++Vword u v w++mu=nu++Dword u v w++z ∧
      y q++Dword u v w++mu=nu++Vword u v w++y q := by
  obtain ⟨t,s,hx,hy,hpos,hls,H⟩ := ordered_shifts E hl
  obtain ⟨⟨g0,Eg0⟩,⟨h0,Eh0⟩⟩ := shift_cuts H
  have htU := gap_at_least_U M (List.length_pos_iff.1 hpos) Eg0
  have hsU : (Uword u v).length≤s.length := by omega
  have hsD := gap_at_least_D M hsU Eh0
  have htD : (Dword u v w).length≤t.length := by omega
  have Upre0 : Uword u v <+: t++Uword u v := ⟨g0,Eg0⟩
  have Upre : Uword u v <+: t :=
    List.prefix_of_prefix_length_le Upre0 (List.prefix_append _ _) htU
  obtain ⟨g,hg⟩ := Upre
  have Dsuf0 : Dword u v w <:+ Dword u v w++s := ⟨h0,Eh0.symm⟩
  have Dsuf : Dword u v w <:+ s :=
    List.suffix_of_suffix_length_le Dsuf0 (List.suffix_append _ _) hsD
  obtain ⟨m,hm⟩ := Dsuf
  have lg := congrArg List.length hg
  have lm := congrArg List.length hm
  simp only [Uword,Dword,List.length_append] at lg lm
  have Lg : g.length=m.length+w.length := by omega
  have E' :
      x p++Vword u v w++m++Dword u v w++y q++Dword u v w++m =
        g++Uword u v++x p++Uword u v++g++Vword u v w++y q := by
    apply List.append_cancel_left (as:=Uword u v)
    apply List.append_cancel_right (bs:=Dword u v w)
    simpa only [←hg,←hm,List.append_assoc] using H
  have E'' :
      (x p++Vword u v w++m)++(Dword u v w++y q++Dword u v w++m) =
        (g++Uword u v++x p)++(Uword u v++g++Vword u v w++y q) := by
    simpa only [List.append_assoc] using E'
  have hlen : (x p++Vword u v w++m).length=(g++Uword u v++x p).length := by
    simp only [Vword,Uword,List.length_append]
    omega
  obtain ⟨EX,EY⟩ := List.append_inj E'' hlen
  have EY' : w++y q++Dword u v w++m=g++Vword u v w++y q := by
    apply List.append_cancel_left (as:=Uword u v)
    simpa only [Uword,Dword,List.append_assoc] using EY
  have wpre0 : w <+: g++Vword u v w++y q := by
    rw [←EY']; simp [List.append_assoc]
  have wpre : w <+: g :=
    List.prefix_of_prefix_length_le wpre0 (by simp [List.append_assoc]) (by omega)
  obtain ⟨nu,hnu⟩ := wpre
  have hglen := congrArg List.length hnu
  simp only [List.length_append] at hglen
  have hnuLen : nu.length=m.length := by omega
  have EY'' : y q++Dword u v w++m=nu++Vword u v w++y q := by
    apply List.append_cancel_left (as:=w)
    simpa only [←hnu,List.append_assoc] using EY'
  have EX' : x p++Vword u v w++m=w++nu++Uword u v++x p := by
    simpa only [←hnu,List.append_assoc] using EX
  have wpreX : w <+: x p++Vword u v w++m := by rw [EX']; simp [List.append_assoc]
  obtain ⟨z,hz⟩ := first_word_contains_w M p.1.property wpreX
  change w++z=x p at hz
  have EX'' : z++Vword u v w++m=nu++Dword u v w++z := by
    apply List.append_cancel_left (as:=w)
    rw [←hz] at EX'
    simpa only [Dword,Uword,List.append_assoc] using EX'
  refine ⟨z,nu,m,hz.symm,?_,?_,hnuLen,EX'',EY''⟩
  · simpa only [Dword,Uword,←hg,←hnu,List.append_assoc] using hx
  · simpa only [←hm,List.append_assoc] using hy

end FA
