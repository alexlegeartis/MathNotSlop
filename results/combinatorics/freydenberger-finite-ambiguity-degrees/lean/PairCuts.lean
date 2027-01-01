import Base
namespace FA
open List

/-- Recover the source's prefix/suffix meaning from its finite cut lengths. -/
theorem noCommon_forbidden {s t z : Word} (h : NoCommon s t)
    (hp : z <+: s) (hs : z <:+ t) (hn : z≠[])
    (hlt : z.length<s.length) (hlt' : z.length<t.length) : False := by
  have H := h ⟨z.length,hlt⟩ (List.length_pos_iff.2 hn) hlt'
  exact H ((List.prefix_iff_eq_take.mp hp).symm.trans (List.suffix_iff_eq_drop.mp hs))

theorem noIntertwine_forbidden {s p q t : Word} (h : NoIntertwine s)
    (hp : p <+: s) (hq : q <:+ s) (hnp : p≠[]) (hnq : q≠[])
    (hlp : p.length<s.length) (hlq : q.length<s.length) (E : p++t=t++q) : False := by
  have H := h ⟨p.length,hlp⟩ ⟨q.length,hlq⟩
    (List.length_pos_iff.2 hnp) (List.length_pos_iff.2 hnq) t
  exact H (by simpa only [←List.prefix_iff_eq_take.mp hp,←List.suffix_iff_eq_drop.mp hq] using E)

def Dword (u v w : Word) : Word := u++v++w
def Vword (u v w : Word) : Word := v++w++u
def Uword (u v : Word) : Word := u++v

/-- Lemma 9 Claim A1's first comparison, proved by the no-intertwining condition. -/
theorem gap_at_least_U {u v w t s : Word} (M : MSHyp u v w)
    (ht : t≠[]) (E : Uword u v++s=t++Uword u v) : (Uword u v).length≤t.length := by
  by_contra hn
  have hl : t.length<(Uword u v).length := by omega
  have hls : s.length=t.length := by
    have H := congrArg List.length E
    simp only [List.length_append] at H
    omega
  have hsn : s≠[] := by
    have ht' := List.length_pos_iff.2 ht
    exact List.length_pos_iff.1 (by omega)
  have hp0 : t <+: Uword u v++s := by rw [E]; exact List.prefix_append _ _
  have hp : t <+: Uword u v :=
    List.prefix_of_prefix_length_le hp0 (List.prefix_append _ _) hl.le
  have hs0 : s <:+ t++Uword u v := by rw [←E]; exact List.suffix_append _ _
  have hs : s <:+ Uword u v :=
    List.suffix_of_suffix_length_le hs0 (List.suffix_append _ _) (by omega)
  exact noIntertwine_forbidden (s:=Uword u v) M.iv hp hs ht hsn hl (by omega) E.symm

/-- The gap cannot lie between |uv| and |uvw|, even at |uv|. Otherwise
a proper nonempty border of uvw is forced. -/
theorem gap_at_least_D {u v w s t : Word} (M : MSHyp u v w)
    (hl : (Uword u v).length≤s.length) (E : Dword u v w++s=t++Dword u v w) :
    (Dword u v w).length≤s.length := by
  by_contra hn
  have hsD : s.length<(Dword u v w).length := by omega
  have hD : Dword u v w <:+ Dword u v w++s := by rw [E]; exact List.suffix_append _ _
  have hsuf : s <:+ Dword u v w :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hD hsD.le
  have hlvw : (v++w).length≤s.length := by
    simp only [Uword,List.length_append] at hl ⊢
    rw [←M.uw]; omega
  have hvwD : v++w <:+ Dword u v w := ⟨u,by simp [Dword,List.append_assoc]⟩
  have hvws : v++w <:+ s := List.suffix_of_suffix_length_le hvwD hsuf hlvw
  obtain ⟨q,hq⟩ := hvws
  have hql : q.length<u.length := by
    have H := congrArg List.length hq
    simp only [Dword,List.length_append] at H hsD
    omega
  have F : Dword u v w++q=t++u := by
    have E' := E
    rw [←hq] at E'
    apply List.append_cancel_right (bs:=v++w)
    simpa only [Dword,List.append_assoc] using E'
  have hq0 : q <:+ t++u := by rw [←F]; exact List.suffix_append _ _
  have hqu : q <:+ u :=
    List.suffix_of_suffix_length_le hq0 (List.suffix_append _ _) hql.le
  obtain ⟨p,hp⟩ := hqu
  have F' : Dword u v w=t++p := by
    have F0 := F.trans (congrArg (fun z=>t++z) hp.symm)
    exact List.append_cancel_right (by simpa only [List.append_assoc] using F0)
  have hpre : p <+: Dword u v w :=
    (show p <+: u from ⟨q,hp⟩).trans ⟨v++w,by simp [Dword,List.append_assoc]⟩
  have hsuf' : p <:+ Dword u v w := ⟨t,F'.symm⟩
  have hpl := congrArg List.length hp
  simp only [List.length_append] at hpl
  have hvpos := List.length_pos_iff.2 M.vn
  have hpD : p.length<(Dword u v w).length := by simp only [Dword,List.length_append]; omega
  exact noCommon_forbidden (s:=Dword u v w) (t:=Dword u v w) M.border hpre hsuf'
    (List.length_pos_iff.1 (by omega)) hpD hpD

/-- If x V h begins with w, then the nonempty x already begins with the entire w.
The short-x alternative contradicts the other border condition. -/
theorem first_word_contains_w {u v w X h : Word} (M : MSHyp u v w)
    (hX : X≠[]) (hp : w <+: X++Vword u v w++h) :
    w <+: X := by
  by_cases hl : w.length≤X.length
  · exact List.prefix_of_prefix_length_le hp (by simp [List.append_assoc]) hl
  have hlt : X.length<w.length := by omega
  have hXpre : X <+: w :=
    List.prefix_of_prefix_length_le (by simp [List.append_assoc]) hp hlt.le
  obtain ⟨q,hq⟩ := hXpre
  obtain ⟨s,hs⟩ := hp
  have hs0 := (congrArg (fun z=>z++s) hq).trans hs
  have E : Vword u v w++h=q++s := by
    apply List.append_cancel_left (as:=X)
    simpa only [List.append_assoc] using hs0.symm
  have hql : q.length<v.length := by
    have H := congrArg List.length hq
    simp only [List.length_append] at H
    have hpos := List.length_pos_iff.2 hX
    rw [←M.uw] at H
    rw [←M.uv]
    omega
  have hqpos : 0<q.length := by
    have H := congrArg List.length hq
    simp only [List.length_append] at H
    omega
  have hq0 : q <+: Vword u v w++h := by rw [E]; exact List.prefix_append _ _
  have hqv : q <+: v :=
    List.prefix_of_prefix_length_le hq0 (by simp [Vword,List.append_assoc]) hql.le
  have hqw : q <:+ w := ⟨X,hq⟩
  exact False.elim (noCommon_forbidden M.vw hqv hqw (List.length_pos_iff.1 hqpos)
    hql (by rw [←M.uw, M.uv]; exact hql))

end FA
