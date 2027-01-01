import Transfer
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A]

lemma pay_eq_fitted (π:A→ℝ) {u z T:List (Option A)} (h:u.length=z.length)
    (hu:Fits u T) (hz:Fits z T) : pay π u T=pay π z T := by
  induction u generalizing z T with
  | nil => have : z=[]:=List.length_eq_zero_iff.mp h.symm; subst z; rfl
  | cons a u ih =>
    cases z with
    | nil => simp at h
    | cons b z =>
      cases T with
      | nil => simp [pay]
      | cons c T =>
        obtain ⟨ha,hua⟩:=fits_cons.mp hu
        obtain ⟨hb,hzb⟩:=fits_cons.mp hz
        have hd:delta π a c=delta π b c := by
          cases c with
          | none => rfl
          | some x => rw [ha x rfl,hb x rfl]
        rw [pay,pay,hd,ih (by simpa using h) hua hzb]

lemma suffix_fit_iff {m:Model A} {r:Bool} (hr:m.allowed r) {E v:List A}
    (hE:m.motif E) (hv:m.motif v) {a:ℕ} (ha:a≤E.length) :
    Fits ((E.drop a).map some) (m.template r v) ↔ Fits ((m.template r E).drop a) (m.template r v) := by
  constructor
  · intro h
    refine ⟨by simpa using h.1,?_⟩
    intro i hi b hb
    simp only [List.length_drop,template_length] at hi
    have hi':i<(E.drop a).length := by simpa using hi
    have hm:= (template_spec.mp hb).1
    have hmark:=terminal_mark hr hE hv ha h hi' hm
    have H:=h.2 i (by simpa using hi') b hb
    rw [List.getElem?_map,List.getElem?_drop] at H
    have H':E[a+i]?=some b := by
      cases e:E[a+i]? <;> simp_all
    rw [List.getElem?_drop]
    exact template_spec.mpr ⟨hmark,H'⟩
  · intro h
    refine ⟨by simpa using h.1,?_⟩
    intro i hi b hb
    simp only [List.length_map,List.length_drop] at hi
    have hspec:=h.2 i (by simpa using hi) b hb
    rw [List.getElem?_drop] at hspec
    rw [List.getElem?_map,List.getElem?_drop,(template_spec.mp hspec).2]
    rfl

lemma suffix_pay_eq {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool} (hr:m.allowed r)
    {E v:List A} (hE:m.motif E) (hv:m.motif v) (a:ℕ) :
    pay π ((E.map some).drop a) (m.template r v) = pay π ((m.template r E).drop a) (m.template r v) := by
  rw [←List.map_drop]
  by_cases ha:a≤E.length
  · have hh:=suffix_fit_iff hr hE hv ha
    by_cases H:Fits ((E.drop a).map some) (m.template r v)
    · exact pay_eq_fitted π (by simp) H (hh.mp H)
    · rw [pay_zero_of_not_fits hp H,pay_zero_of_not_fits hp (fun h=>H (hh.mpr h))]
  · rw [List.drop_of_length_le (le_of_not_ge ha),List.map_nil,
      List.drop_of_length_le (by rw [template_length]; exact le_of_not_ge ha)]

lemma overlap_eq_of_suffix_pay {π:A→ℝ} {α:ℝ} {T:List (Option A)} {u z:List (Option A)}
    (h:u.length=z.length) (hp:∀ a, pay π (u.drop a) T=pay π (z.drop a) T) :
    overlap π α T u=overlap π α T z := by
  induction u generalizing z with
  | nil => have :z=[]:=List.length_eq_zero_iff.mp h.symm; subst z; rfl
  | cons a u ih => cases z with
    | nil => simp at h
    | cons b z =>
      have hl:u.length=z.length := by simpa using h
      have hp0:=hp 0; simp only [List.drop_zero] at hp0
      rw [overlap_cons,overlap_cons,hl,hp0,ih hl (fun j =>by simpa using hp (j+1))]

lemma overlap_masked_motif {π:A→ℝ} (hp:∀ a,0<π a) (α:ℝ) {m:Model A} {r:Bool} (hr:m.allowed r)
    {E v:List A} (hE:m.motif E) (hv:m.motif v) :
    overlap π α (m.template r v) (E.map some)=overlap π α (m.template r v) (m.template r E) :=
  overlap_eq_of_suffix_pay (by simp) (suffix_pay_eq hp hr hE hv)

/-- Earliest start of any motif in a good terminal history; all motif
occurrences end at the last letter by goodness. -/
lemma longest_motif {m:Model A} {w:List A} (hg:m.good w) (hl:¬m.live w) :
    ∃ a:ℕ, a≤w.length ∧ m.motif (w.drop a) ∧ m.good (w.drop a) ∧
      ∀ b v,m.motif v → At v w b → a≤b := by
  classical
  have hex : ∃ a:ℕ, ∃ v, m.motif v ∧ At v w a := by
    by_contra! h
    exact hl (fun v i hv hi => h i v hv hi)
  let a:=Nat.find hex
  obtain ⟨v,hv,ha⟩:=Nat.find_spec hex
  have he:=hg v a hv ha
  have hb:a≤w.length:=by omega
  have hEq:=at_suffix_eq ha he
  refine ⟨a,hb,hEq ▸ hv,good_of_suffix hg ⟨w.take a,List.take_append_drop a w⟩,?_⟩
  intro b z hz hb'
  exact Nat.find_min' hex ⟨z,hz,hb'⟩

lemma earlier_pay_zero {π:A→ℝ} (hp:∀ a,0<π a) {m:Model A} {r:Bool}
    {w v:List A} {a:ℕ} (ha:a≤w.length) (hE:m.motif (w.drop a))
    (hmin:∀ b u,m.motif u → At u w b → a≤b)
    (hv:m.motif v) {b:ℕ} (hb:b<a) :
    pay π ((w.drop b).map some) (m.template r v)=0 := by
  apply pay_zero_of_not_fits hp
  intro hfit
  have hl:=hfit.1
  simp only [List.length_map,template_length,List.length_drop] at hl
  have hElo:=hE.1
  simp only [List.length_drop] at hElo
  have hEhi:=hE.2.1
  have hvhi:=hv.2.1
  have hP0: m.P.length≤(w.drop b).length := by simp; omega
  have hP:=transfer_P hfit hv.2.2.1 (le_refl m.P.length) (by simpa using hP0)
  rw [List.take_length] at hP
  have hS0:m.S.length≤(w.drop a).length:=motif_S_le hE
  have hS:=at_trans hE.2.2.2 (at_drop_self w a ha)
  simp only [List.length_drop] at hS0 hS
  have hspos:a+(w.length-a-m.S.length)=w.length-m.S.length := by omega
  rw [hspos] at hS
  have hS' := at_to_drop hS (show b≤w.length-m.S.length by omega)
  have he:(w.length-m.S.length)-b=(w.drop b).length-m.S.length:=by simp; omega
  rw [he] at hS'
  have hm : m.motif (w.drop b) := ⟨by simp; omega,by simp; omega,hP,hS'⟩
  exact (not_le_of_gt hb) (hmin b _ hm (at_drop_self w b (by omega)))

lemma overlap_drop_zeros {π:A→ℝ} {α:ℝ} {T:List (Option A)} {w:List (Option A)}
    (k:ℕ) (hk:k≤w.length) (hz:∀ j<k, pay π (w.drop j) T=0) :
    overlap π α T w=overlap π α T (w.drop k) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp at hk
    | cons c t =>
      have h0 := hz 0 (Nat.zero_lt_succ k)
      simp only [List.drop_zero] at h0
      rw [overlap_cons,h0,mul_zero,zero_add,List.drop_succ_cons]
      exact ih (by simpa using hk) (fun j hj => by simpa using hz (j+1) (by omega))

/-- Exact source terminal row, including early starts before the longest suffix
and matched partial copies of the prefix/refined suffix. -/
theorem terminal_row {π:A→ℝ} (hp:∀ a,0<π a) (α:ℝ) {m:Model A} {r:Bool} (hr:m.allowed r)
    {w:List A} (hg:m.good w) (hl:¬m.live w) :
    ∃ E, m.motif E ∧ m.good E ∧ ∀ v, m.motif v →
      overlap π α (m.template r v) (w.map some)=overlap π α (m.template r v) (m.template r E) := by
  obtain ⟨a,ha,hm,hgood,hmin⟩:=longest_motif hg hl
  refine ⟨w.drop a,hm,hgood,?_⟩
  intro v hv
  rw [overlap_drop_zeros a (by simpa using ha) (fun j hj=>by
    rw [←List.map_drop]
    exact earlier_pay_zero hp ha hm hmin hv hj),←List.map_drop]
  exact overlap_masked_motif hp α hr hm hv

end
end Poz
