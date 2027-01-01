import Base
namespace FA
private lemma probe (x a y : Word) (ha : a ≠ []) (n : ℕ) (hn : n ≤ x.length) :
    (x ++ a ++ y)[n]? = if n = x.length then a.head? else x[n]? := by
  rw [List.append_assoc]
  split
  · next he =>
      rw [he, List.getElem?_append_right (le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]
      cases a with
      | nil => contradiction
      | cons => rfl
  · next he => exact List.getElem?_append_left (lt_of_le_of_ne hn he)

private lemma edge {x a y z b w : Word} (h : x ++ a ++ y = z ++ b ++ w)
    (ha : a ≠ []) (hb : b ≠ []) (n : ℕ) (hx : n ≤ x.length) (hz : n ≤ z.length) :
    (if n = x.length then a.head? else x[n]?) =
      (if n = z.length then b.head? else z[n]?) := by
  rw [← probe x a y ha n hx, ← probe z b w hb n hz, h]

private lemma back {x a y z b w : Word} (h : x ++ a ++ y = z ++ b ++ w)
    (ha : a ≠ []) (hb : b ≠ []) (n : ℕ) (hy : n ≤ y.length) (hw : n ≤ w.length) :
    (if n = y.length then a.getLast? else y.reverse[n]?) =
      (if n = w.length then b.getLast? else w.reverse[n]?) := by
  have hr : y.reverse ++ a.reverse ++ x.reverse = w.reverse ++ b.reverse ++ z.reverse := by
    simpa only [List.reverse_append,List.append_assoc] using congrArg List.reverse h
  simpa only [List.length_reverse,List.head?_reverse] using
    edge hr (by simpa using ha) (by simpa using hb) n (by simpa using hy) (by simpa using hw)

set_option maxHeartbeats 1500000 in
theorem noA3 {D V θ ρ δ π ζ η : Word} (hD : D ≠ []) (hV : V ≠ [])
    (hf : D.head? ≠ V.head?) (hl : D.getLast? ≠ V.getLast?)
    (ht : θ.length = ρ.length) (hd : δ.length = π.length)
    (e1 : θ ++ V ++ δ = δ ++ D ++ θ)
    (e2 : η ++ D ++ ρ = θ ++ D ++ η)
    (e3 : ζ ++ V ++ ρ = θ ++ D ++ ζ)
    (e4 : ζ ++ D ++ δ = π ++ D ++ ζ)
    (e5 : η ++ D ++ δ = π ++ V ++ η) : False := by
  let n := min (min θ.length δ.length) (min η.length ζ.length)
  have ht' : n ≤ θ.length := by unfold n; omega
  have hd' : n ≤ δ.length := by unfold n; omega
  have he' : n ≤ η.length := by unfold n; omega
  have hz' : n ≤ ζ.length := by unfold n; omega
  have hp' : n ≤ π.length := by rw [← hd]; exact hd'
  have hr' : n ≤ ρ.length := by rw [← ht]; exact ht'
  have hm : n = θ.length ∨ n = δ.length ∨ n = η.length ∨ n = ζ.length := by unfold n; omega
  have f1 := edge e1 hV hD n ht' hd'
  have f2 := edge e2 hD hD n he' ht'
  have f3 := edge e3 hV hD n hz' ht'
  have f4 := edge e4 hD hD n hz' hp'
  have f5 := edge e5 hD hV n he' hp'
  have b1 := back e1 hV hD n hd' ht'
  have b2 := back e2 hD hD n hr' he'
  have b3 := back e3 hV hD n hr' hz'
  have b4 := back e4 hD hD n hd' hz'
  have b5 := back e5 hD hV n hd' he'
  rw [← hd] at f4 f5
  rw [← ht] at b2 b3
  clear e1 e2 e3 e4 e5 ht hd hD hV ht' hd' he' hz' hp' hr'
  by_cases t : n = θ.length <;> by_cases d : n = δ.length <;>
    by_cases e : n = η.length <;> by_cases z : n = ζ.length <;>
    grind only
end FA
