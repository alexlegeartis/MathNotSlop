import PairSplice
import A3
namespace FA
open List

theorem uv_heads_distinct {u v w : Word} (M : MSHyp u v w) : u.head?≠v.head? := by
  intro E
  let a := u.head M.un
  have hu : u.head?=some a := List.head?_eq_some_head M.un
  have hv : v.getLast?=some a := M.ev.symm.trans (E.symm.trans hu)
  have hp : [a] <+: Uword u v :=
    (List.singleton_prefix_iff_head?_eq_some.2 hu).trans (List.prefix_append _ _)
  have hs : [a] <:+ Uword u v :=
    (List.singleton_suffix_iff_getLast?_eq_some.2 hv).trans (List.suffix_append _ _)
  have huL := List.length_pos_iff.2 M.un
  have hvL := List.length_pos_iff.2 M.vn
  have hl : [a].length<(Uword u v).length := by simp only [Uword,List.length_append,List.length_cons,List.length_nil]; omega
  exact noIntertwine_forbidden M.iv hp hs (by simp) (by simp) hl hl (t:=[]) rfl

theorem uw_head_last_distinct {u v w : Word} (M : MSHyp u v w) : u.head?≠w.getLast? := by
  intro E
  let a := u.head M.un
  have hu : u.head?=some a := List.head?_eq_some_head M.un
  have hw : w.getLast?=some a := E.symm.trans hu
  have hp : [a] <+: Dword u v w :=
    (List.singleton_prefix_iff_head?_eq_some.2 hu).trans ⟨v++w,by simp [Dword,List.append_assoc]⟩
  have hs : [a] <:+ Dword u v w :=
    (List.singleton_suffix_iff_getLast?_eq_some.2 hw).trans (List.suffix_append _ _)
  have huL := List.length_pos_iff.2 M.un
  have hvL := List.length_pos_iff.2 M.vn
  have hl : [a].length<(Dword u v w).length := by simp only [Dword,List.length_append,List.length_cons,List.length_nil]; omega
  exact noCommon_forbidden M.border hp hs (by simp) hl hl

theorem D_head {u v w : Word} (M : MSHyp u v w) : (Dword u v w).head?=u.head? := by
  simp [Dword,List.head?_eq_some_head M.un]
theorem V_head {u v w : Word} (M : MSHyp u v w) : (Vword u v w).head?=v.head? := by
  simp [Vword,List.head?_eq_some_head M.vn]
theorem D_last {u v w : Word} (M : MSHyp u v w) : (Dword u v w).getLast?=w.getLast? := by
  simp [Dword,List.getLast?_eq_some_getLast M.wn]
theorem V_last {u v w : Word} (M : MSHyp u v w) : (Vword u v w).getLast?=u.getLast? := by
  simp [Vword,List.getLast?_eq_some_getLast M.un]

theorem DV_heads {u v w : Word} (M : MSHyp u v w) :
    (Dword u v w).head?≠(Vword u v w).head? := by
  rw [D_head M,V_head M]; exact uv_heads_distinct M
theorem DV_lasts {u v w : Word} (M : MSHyp u v w) :
    (Dword u v w).getLast?≠(Vword u v w).getLast? := by
  rw [D_last M,V_last M,←M.eu]
  exact (uw_head_last_distinct M).symm

/-- Compose two consecutive splices. The extreme pair has concatenated gaps;
cancellation then gives the five-equation obstruction directly. -/
theorem three_ordered_impossible {u v w : Word} (M : MSHyp u v w) {p q r : Pair}
    (E1 : component u v w p=component u v w q)
    (E2 : component u v w q=component u v w r)
    (h1 : (x p).length<(x q).length) (h2 : (x q).length<(x r).length) : False := by
  let D := Dword u v w
  let V := Vword u v w
  obtain ⟨z,θ,ρ,hxp,hxq,hyp,hθρ,eX1,eY1⟩ := pair_form M E1 h1
  obtain ⟨z1,π,δ,hxq1,hxr,hyq,hπδ,eX2,eY2⟩ := pair_form M E2 h2
  obtain ⟨z2,nu,mu,hxp2,hxr2,hyp2,hnu,eX3,eY3⟩ :=
    pair_form M (E1.trans E2) (h1.trans h2)
  change x p=w++z at hxp
  change x q=x p++D++θ at hxq
  change y p=ρ++D++y q at hyp
  change z++V++ρ=θ++D++z at eX1
  change x q=w++z1 at hxq1
  change x r=x q++D++π at hxr
  change y q=δ++D++y r at hyq
  change z1++V++δ=π++D++z1 at eX2
  change y r++D++δ=π++V++y r at eY2
  change x p=w++z2 at hxp2
  change x r=x p++D++nu at hxr2
  change y p=mu++D++y r at hyp2
  change z2++V++mu=nu++D++z2 at eX3
  change y r++D++mu=nu++V++y r at eY3
  have hz2 : z2=z := List.append_cancel_left (hxp2.symm.trans hxp)
  have hz1 : z1=z++D++θ := by
    have H := hxq1.symm.trans hxq
    rw [hxp] at H
    exact List.append_cancel_left (by simpa only [List.append_assoc] using H)
  have hn : nu=θ++D++π := by
    have H := hxr2.symm.trans hxr
    rw [hxq] at H
    exact List.append_cancel_left (as:=x p++D) (by simpa only [List.append_assoc] using H)
  have hm : mu=ρ++D++δ := by
    have H := hyp2.symm.trans hyp
    rw [hyq] at H
    exact List.append_cancel_right (bs:=D++y r) (by simpa only [List.append_assoc] using H)
  rw [hz2,hn,hm] at eX3
  rw [hn,hm] at eY3
  have e4 : z++D++δ=π++D++z := by
    have H : (z++V++ρ)++(D++δ)=(θ++D)++(π++D++z) := by
      simpa only [List.append_assoc] using eX3
    rw [eX1] at H
    exact List.append_cancel_left (as:=θ++D) (by simpa only [List.append_assoc] using H)
  have e2 : y r++D++ρ=θ++D++y r := by
    have H : (y r++D++ρ)++(D++δ)=(θ++D)++(π++V++y r) := by
      simpa only [List.append_assoc] using eY3
    rw [←eY2] at H
    exact List.append_cancel_right (bs:=D++δ) (by simpa only [List.append_assoc] using H)
  have e1 : θ++V++δ=δ++D++θ := by
    rw [hz1] at eX2
    have H : (z++D)++(θ++V++δ)=(π++D++z)++(D++θ) := by
      simpa only [List.append_assoc] using eX2
    rw [←e4] at H
    exact List.append_cancel_left (as:=z++D) (by simpa only [List.append_assoc] using H)
  exact noA3 (D:=D) (V:=V) (θ:=θ) (ρ:=ρ) (δ:=δ) (π:=π) (ζ:=z) (η:=y r)
    (by simp [D,Dword,M.un]) (by simp [V,Vword,M.vn])
    (DV_heads M) (DV_lasts M) hθρ hπδ.symm e1 e2 eX1 e4 eY2

end FA
