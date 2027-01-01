import Base
open scoped BigOperators
namespace Poz
noncomputable section
local instance propDec (p:Prop) : Decidable p := Classical.propDecidable p
variable {A : Type*}

/-- An occurrence at a zero-based position, including its endpoint bound. -/
def At (q w:List A) (a:ℕ) : Prop :=
  a+q.length≤w.length ∧ ∀ j, j<q.length → w[a+j]?=q[j]?
lemma at_self (w:List A) : At w w 0 := by simp [At]
lemma at_trans {q u w:List A} {a b:ℕ} (h:At q u a) (g:At u w b) : At q w (b+a) := by
  have h1:=h.1
  have g1:=g.1
  refine ⟨by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc,g.2 (a+j) (by omega),h.2 j hj]
lemma at_take {q w:List A} {a k:ℕ} (h:At q w a) (hk:k≤q.length) : At (q.take k) w a := by
  have h1:=h.1
  refine ⟨by simp [List.length_take_of_le hk]; omega,?_⟩
  intro j hj
  rw [List.length_take_of_le hk] at hj
  rw [List.getElem?_take_of_lt hj,h.2 j (hj.trans_le hk)]
lemma at_drop {q w:List A} {a k:ℕ} (h:At q w a) (hk:k≤q.length) : At (q.drop k) w (a+k) := by
  have h1:=h.1
  refine ⟨by simp; omega,?_⟩
  intro j hj
  rw [List.length_drop] at hj
  rw [List.getElem?_drop,Nat.add_assoc,h.2 (k+j) (by omega)]
lemma at_to_drop {q w:List A} {a k:ℕ} (h:At q w a) (hk:k≤a) : At q (w.drop k) (a-k) := by
  have h1:=h.1
  refine ⟨by simp; omega,?_⟩
  intro j hj
  rw [List.getElem?_drop,show k+(a-k+j)=a+j by omega,h.2 j hj]
lemma at_drop_self (w:List A) (k:ℕ) (hk:k≤w.length) : At (w.drop k) w k := by
  simpa using at_drop (at_self w) hk
lemma at_take_self (w:List A) (k:ℕ) (hk:k≤w.length) : At (w.take k) w 0 := at_take (at_self w) hk
lemma at_same {q r w:List A} {a:ℕ} (h:At q w a) (g:At r w a) (hl:q.length=r.length) : q=r := by
  apply List.ext_getElem?
  intro j
  by_cases hj:j<q.length
  · exact (h.2 j hj).symm.trans (g.2 j (by omega))
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
lemma at_suffix_eq {q w:List A} {a:ℕ} (h:At q w a) (he:a+q.length=w.length) :
    q=w.drop a := by
  apply at_same h (at_drop_self w a (by omega))
  simp; omega
lemma at_suffix {q w:List A} (h:q <:+ w) : At q w (w.length-q.length) := by
  obtain ⟨r,rfl⟩:=h
  have hh : (r++q).length-q.length=r.length := by simp
  rw [hh]
  refine ⟨by simp,?_⟩
  intro j hj
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
lemma suffix_drop_eq {q w:List A} (h:q <:+ w) : q=w.drop (w.length-q.length) :=
  at_suffix_eq (at_suffix h) (by have := h.length_le; omega)
lemma at_append_left {q w:List A} {i:ℕ} (h:At q w i) (v:List A) : At q (w++v) i := by
  have h1:=h.1
  refine ⟨by simp; omega,?_⟩
  intro j hj
  rw [List.getElem?_append_left (by omega),h.2 j hj]
lemma at_append_right (q w:List A) : At q (w++q) w.length := by
  refine ⟨by simp,?_⟩
  intro j hj
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
lemma at_take_ambient {q w:List A} {i k:ℕ} (h:At q w i) (hk:i+q.length≤k) : At q (w.take k) i := by
  have h1:=h.1
  refine ⟨by simp; omega,?_⟩
  intro j hj
  rw [List.getElem?_take_of_lt (by omega),h.2 j hj]
lemma at_of_suffix {q w:List A} {i:ℕ} (h:At q w i) (hEnd:i+q.length=w.length) : q <:+ w := by
  refine ⟨w.take i,?_⟩
  rw [at_suffix_eq h hEnd,List.take_append_drop]

/-- Exactly the source's nonempty two-box model and finite gap interval. -/
structure Model (A:Type*) where
  P : List A
  S : List A
  d1 : ℕ
  d2 : ℕ
  Ppos : 0<P.length
  Spos : 0<S.length
  gap : d1≤d2

def Model.maxLen (m:Model A) := m.P.length+m.S.length+m.d2

def Model.motif (m:Model A) (w:List A) : Prop :=
  m.P.length+m.S.length+m.d1≤w.length ∧ w.length≤m.maxLen ∧
  At m.P w 0 ∧ At m.S w (w.length-m.S.length)

def Model.live (m:Model A) (w:List A) : Prop := ∀ v i, m.motif v → ¬At v w i

def Model.good (m:Model A) (w:List A) : Prop := ∀ v i, m.motif v → At v w i → i+v.length=w.length

lemma motif_length_pos {m:Model A} {w:List A} (h:m.motif w) : 0<w.length := by
  have := h.1; have := m.Ppos; omega
lemma motif_S_le {m:Model A} {w:List A} (h:m.motif w) : m.S.length≤w.length := by
  have := h.1; omega
lemma motif_P_le {m:Model A} {w:List A} (h:m.motif w) : m.P.length≤w.length := by
  have := h.1; omega

lemma live_nil (m:Model A) : m.live [] := by
  intro v i hv hi
  have hpos:=motif_length_pos hv; have hle:i+v.length≤0:=hi.1; omega
lemma live_good {m:Model A} {w:List A} (h:m.live w) : m.good w :=
  fun v i hv hi => False.elim (h v i hv hi)
lemma live_of_factor {m:Model A} {u w:List A} {a:ℕ} (h:m.live w) (hu:At u w a) : m.live u :=
  fun v i hv hi => h v (a+i) hv (at_trans hi hu)
lemma good_of_suffix {m:Model A} {u w:List A} (h:m.good w) (hu:u <:+ w) : m.good u := by
  intro v i hv hi
  have := h v (w.length-u.length+i) hv (at_trans hi (at_suffix hu))
  have := hu.length_le; omega
lemma good_append_single {m:Model A} {w:List A} (h:m.live w) (a:A) : m.good (w++[a]) := by
  intro v i hv hi
  have H := hi.1; simp only [List.length_append,List.length_singleton] at H ⊢
  by_contra! hne
  have hh:i+v.length≤w.length := by omega
  apply h v i hv
  refine ⟨hh,?_⟩
  intro j hj
  rw [←hi.2 j hj,List.getElem?_append_left (by omega)]

lemma motif_concat (m:Model A) (g:List A) (h1:m.d1≤g.length) (h2:g.length≤m.d2) :
    m.motif (m.P++g++m.S) := by
  refine ⟨by simp; omega,by simp [Model.maxLen]; omega,?_,?_⟩
  · exact at_append_left (at_append_left (at_self m.P) g) m.S
  · have hh:(m.P++g++m.S).length-m.S.length=(m.P++g).length := by simp; omega
    rw [hh]; exact at_append_right _ _
lemma motif_exists (m:Model A) : ∃ v, m.motif v := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil m.P (List.ne_nil_iff_length_pos.mpr m.Ppos)
  exact ⟨_,motif_concat m (List.replicate m.d1 x) (by simp) (by simpa using m.gap)⟩

/-- Marked positions: complete copies of P, terminal S, and in the refined
source scheme all suffixes which are prefixes of P (equivalently the longest). -/
def Model.mark (m:Model A) (refineSuffix:Bool) (w:List A) (i:ℕ) : Prop :=
  (∃ a, At m.P w a ∧ a≤i ∧ i<a+m.P.length) ∨
  w.length-m.S.length≤i ∨
  (refineSuffix=true ∧ ∃ k, k≤m.P.length ∧ k≤w.length ∧
    At (m.P.take k) w (w.length-k) ∧ w.length-k≤i)

noncomputable def Model.template (m:Model A) (r:Bool) (w:List A) : List (Option A) := by
  classical
  exact List.ofFn (fun i:Fin w.length => if m.mark r w i then some w[i] else none)
@[simp] lemma template_length (m:Model A) (r:Bool) (w:List A) :
    (m.template r w).length=w.length := by simp [Model.template]

lemma template_get (m:Model A) (r:Bool) (w:List A) {i:ℕ} (hi:i<w.length) :
    (m.template r w)[i]? = if m.mark r w i then some w[i]? else some none := by
  classical
  rw [Model.template,List.getElem?_ofFn,dif_pos hi]
  by_cases hm:m.mark r w i
  · simp [hm,List.getElem?_eq_getElem hi]
  · simp [hm]
lemma template_spec {m:Model A} {r:Bool} {w:List A} {i:ℕ} {a:A} :
    (m.template r w)[i]?=some (some a) ↔ m.mark r w i ∧ w[i]?=some a := by
  classical
  constructor
  · intro h
    have hi := (List.getElem?_eq_some_iff.mp h).1
    rw [template_length] at hi
    rw [template_get m r w hi] at h
    split at h
    · exact ⟨by assumption,Option.some.inj h⟩
    · simp at h
  · rintro ⟨hm,ha⟩
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    rw [template_get m r w hi,if_pos hm,ha]

lemma template_fits_self (m:Model A) (r:Bool) (w:List A) : Fits (w.map some) (m.template r w) := by
  refine ⟨by simp,?_⟩
  intro i hi a ha
  rw [List.getElem?_map,(template_spec.mp ha).2]
  rfl

end
end Poz
