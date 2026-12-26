import PS.Recursive

/-! The rational example in the note and a three-band improvement of it. -/
noncomputable section
namespace PS.Rational
open Sig Set

def a : ℝ := 297/1000
def b : ℝ := 149/500
def q (x : ℝ) := b-a+(x-b)/2 + 3/32*((x-1)^2-(b-1)^2)

def firstPrimitive (x : ℝ) := x^3/32 + 5*x^2/32 - 803603*x/8000000
def secondPrimitive (x : ℝ) :=
  (-9)*x^7/28672 + 9*x^6/4096 + 64232427*x^5/5120000000 + 251802719*x^4/3072000000 +
    255723917655173*x^3/768000000000000 - 164491490655173*x^2/256000000000000 +
    54416836824710337227*x/192000000000000000000

lemma q_int (t : ℝ) : (∫ x in t..1, q x) = firstPrimitive 1 - firstPrimitive t := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    unfold firstPrimitive q a b
    poly_deriv
  · apply Continuous.intervalIntegrable; unfold q; fun_prop

lemma e_int (t : ℝ) :
    (∫ x in t..1, energy q x) = secondPrimitive 1 - secondPrimitive t := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    unfold secondPrimitive energy G q a b
    poly_deriv
  · apply Continuous.intervalIntegrable; unfold energy G q; fun_prop

lemma setup {h t : ℝ} (l : a ≤ h) (m : h ≤ t) (r : t ≤ 1) (e : q t = h-a) :
    Bands (piece a h t q) a h t ∧ Profile (piece a h t q) := by
  have ha : 0 ≤ a := by norm_num [a]
  refine ⟨piece_bands ha l m r _, piece_profile ha l m r e ?_⟩
  intro x y hx hxy hy
  have h₁ := ha.trans (l.trans (m.trans hx))
  unfold q
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg h₁ (h₁.trans hxy)),
    mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-x-y by linarith)]

lemma eval {h t : ℝ} (l : a ≤ h) (m : h ≤ t) (r : t ≤ 1) (e : q t = h-a) :
    (∫ x in (0:ℝ)..1, piece a h t q x) =
      (initial a h t).area + (firstPrimitive 1 - firstPrimitive t) ∧
    (∫ x in (0:ℝ)..1, energy (piece a h t q) x) =
      (initial a h t).cost + (secondPrimitive 1 - secondPrimitive t) := by
  obtain ⟨bands,p⟩ := setup l m r e
  simpa only [q_int, e_int] using bands.integrals (f := q) p (fun _ hx => piece_tail l m e hx.1)

def note := piece a b b q
def noteRate : ℝ := 26064486718249016873853 / 248858630114570000000000

theorem note_eval :
    (∫ x in (0:ℝ)..1, note x)/2 = 204563449/4000000000 ∧
    phi note = 234580380464241151864677/2240000000000000000000000 ∧
    bonus a b b / 64 = 3890413841/32000000000000 ∧ rate note (bonus a b b) = noteRate := by
  obtain ⟨hA,hC⟩ := eval (h := b) (t := b) (by norm_num [a,b]) le_rfl
    (by norm_num [b]) (by norm_num [q])
  unfold rate phi note
  rw [hA,hC]
  norm_num [noteRate, initial, bonus, cost, area, start, flat, up,
    firstPrimitive, secondPrimitive, a, b]

theorem note_checked :
    OrderRate note a b b noteRate ∧ 1047361/10^7 < noteRate ∧ noteRate ≤ packing := by
  obtain ⟨bands,p⟩ := setup (h := b) (t := b) (by norm_num [a,b]) le_rfl
    (by norm_num [b]) (by norm_num [q])
  refine ⟨?_,by norm_num [noteRate],?_⟩ <;> rw [← note_eval.2.2.2]
  · exact bands.exact_rate p
  · exact bands.lower p

/-- Move the catch-up point by 10⁻⁸ in x. The exact gain is smaller than 10⁻¹⁹. -/
def c : ℝ := 29800001/100000000
def h : ℝ := 95360001178800003/320000000000000000
def witness := piece a h c q
def witnessRate : ℝ :=
  245975357025672130054795536537078462662695442329071571499549076555205103 /
  2348524682379138170339220152886266599861945169830248031890271998427199433

theorem witness_eval : rate witness (bonus a h c) = witnessRate := by
  obtain ⟨hA,hC⟩ := eval (h := h) (t := c) (by norm_num [a,h]) (by norm_num [h,c])
    (by norm_num [c]) (by norm_num [q,a,b,h,c])
  unfold rate phi witness
  rw [hA,hC]
  norm_num [witnessRate, initial, bonus, cost, area, start, flat, up,
    firstPrimitive, secondPrimitive, a,h,c]

theorem witness_checked :
    0 < a ∧ a < h ∧ h < c ∧ c < 1 ∧
    Bands witness a h c ∧ Profile witness ∧
    OrderRate witness a h c witnessRate ∧ noteRate < witnessRate ∧
    witnessRate ≤ packing := by
  obtain ⟨bands,p⟩ := setup (h := h) (t := c) (by norm_num [a,h]) (by norm_num [h,c])
    (by norm_num [c]) (by norm_num [q,a,b,h,c])
  refine ⟨by norm_num [a], by norm_num [a,h], by norm_num [h,c], by norm_num [c],
    bands,p,?_,by norm_num [noteRate,witnessRate],?_⟩ <;> rw [← witness_eval]
  · exact bands.exact_rate p
  · exact bands.lower p

end PS.Rational
