import Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MvPolynomial Finset
open scoped BigOperators Classical
namespace GS
noncomputable section

/-- Productive positive rational expressions. The zero expression is handled
    separately when translating the source grammar. -/
inductive Expr (σ : Type*) where
  | const (a : ℝ) (ha : 0 < a)
  | var (i : σ)
  | add (e f : Expr σ)
  | mul (e f : Expr σ)
  | star (e : Expr σ)
namespace Expr
variable {σ : Type*}

def nd : Expr σ → MvPolynomial σ ℝ × MvPolynomial σ ℝ
  | const a _ => (C a,1)
  | var i => (X i,1)
  | add e f => ((nd e).1*(nd f).2+(nd f).1*(nd e).2,(nd e).2*(nd f).2)
  | mul e f => ((nd e).1*(nd f).1,(nd e).2*(nd f).2)
  | star e => ((nd e).2,(nd e).2-(nd e).1)

def num (e : Expr σ) := (nd e).1
def den (e : Expr σ) := (nd e).2
@[simp] lemma num_const (a : ℝ) (ha : 0 < a) : (const a ha : Expr σ).num=C a := rfl
@[simp] lemma den_const (a : ℝ) (ha : 0 < a) : (const a ha : Expr σ).den=1 := rfl
@[simp] lemma num_var (i : σ) : (var i).num=X i := rfl
@[simp] lemma den_var (i : σ) : (var i).den=1 := rfl
@[simp] lemma num_add (e f : Expr σ) : (add e f).num=e.num*f.den+f.num*e.den := rfl
@[simp] lemma den_add (e f : Expr σ) : (add e f).den=e.den*f.den := rfl
@[simp] lemma num_mul (e f : Expr σ) : (mul e f).num=e.num*f.num := rfl
@[simp] lemma den_mul (e f : Expr σ) : (mul e f).den=e.den*f.den := rfl
@[simp] lemma num_star (e : Expr σ) : (star e).num=e.den := rfl
@[simp] lemma den_star (e : Expr σ) : (star e).den=e.den-e.num := rfl

def origin (e : Expr σ) : ℝ := MvPolynomial.eval (fun _=>0) e.num
def Proper : Expr σ→Prop
  | const _ _ => True
  | var _ => True
  | add e f => Proper e ∧ Proper f
  | mul e f => Proper e ∧ Proper f
  | star e => Proper e ∧ e.origin=0

def denoms : Expr σ→Finset (MvPolynomial σ ℝ)
  | const a ha => { (const a ha : Expr σ).den }
  | var i => {(var i).den}
  | add e f => insert (add e f).den (e.denoms∪f.denoms)
  | mul e f => insert (mul e f).den (e.denoms∪f.denoms)
  | star e=>insert (star e).den e.denoms

lemma den_mem (e : Expr σ) : e.den∈e.denoms := by cases e <;> simp [denoms]

def atRad (w : σ→ℝ) (t : ℝ) (p : MvPolynomial σ ℝ) : ℝ :=
  MvPolynomial.eval (fun i=>t*w i) p
def N (e : Expr σ) (w : σ→ℝ) (t : ℝ) : ℝ := atRad w t e.num
def D (e : Expr σ) (w : σ→ℝ) (t : ℝ) : ℝ := atRad w t e.den
def val (e : Expr σ) (w : σ→ℝ) (t : ℝ) : ℝ := e.N w t/e.D w t
def Good (e : Expr σ) (w : σ→ℝ) (t : ℝ) : Prop :=
  ∀ p∈e.denoms,0 < atRad w t p
lemma Good.dpos {e : Expr σ} {w : σ→ℝ} {t : ℝ} (h : e.Good w t) : 0 < e.D w t :=
  h _ (den_mem e)

@[simp] lemma N_const (a : ℝ) (ha : 0 < a) (w : σ→ℝ) (t : ℝ) : (const a ha : Expr σ).N w t=a := by simp [N,atRad]
@[simp] lemma D_const (a : ℝ) (ha : 0 < a) (w : σ→ℝ) (t : ℝ) : (const a ha : Expr σ).D w t=1 := by simp [D,atRad]
@[simp] lemma N_var (i : σ) (w : σ→ℝ) (t : ℝ) : (var i).N w t=t*w i := by simp [N,atRad]
@[simp] lemma D_var (i : σ) (w : σ→ℝ) (t : ℝ) : (var i).D w t=1 := by simp [D,atRad]
@[simp] lemma N_add (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (add e f).N w t=e.N w t*f.D w t+f.N w t*e.D w t := by simp [N,D,atRad]
@[simp] lemma D_add (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (add e f).D w t=e.D w t*f.D w t := by simp [D,atRad]
@[simp] lemma N_mul (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (mul e f).N w t=e.N w t*f.N w t := by simp [N,atRad]
@[simp] lemma D_mul (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (mul e f).D w t=e.D w t*f.D w t := by simp [D,atRad]
@[simp] lemma N_star (e : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (star e).N w t=e.D w t := rfl
@[simp] lemma D_star (e : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (star e).D w t=e.D w t-e.N w t := by simp [D,N,atRad]
lemma N_zero (e : Expr σ) (w : σ→ℝ) : e.N w 0=e.origin := by simp [N,atRad,origin]

lemma good_const (a : ℝ) (ha : 0 < a) (w : σ→ℝ) (t : ℝ) : (const a ha : Expr σ).Good w t := by
  simp [Good,denoms,atRad]
lemma good_var (i : σ) (w : σ→ℝ) (t : ℝ) : (var i).Good w t := by simp [Good,denoms,atRad]
lemma good_add_iff (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (add e f).Good w t ↔ e.Good w t ∧ f.Good w t := by
  constructor
  · intro h
    exact ⟨fun p hp=>h p (mem_insert_of_mem (mem_union_left _ hp)),fun p hp=>h p (mem_insert_of_mem (mem_union_right _ hp))⟩
  · rintro ⟨he,hf⟩ p hp
    rcases mem_insert.mp hp with heq|hp
    · rw [heq]
      change 0 < (add e f).D w t
      rw [D_add]; exact mul_pos he.dpos hf.dpos
    · exact (mem_union.mp hp).elim (he _) (hf _)
lemma good_mul_iff (e f : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (mul e f).Good w t ↔ e.Good w t ∧ f.Good w t := by
  constructor
  · intro h
    exact ⟨fun p hp=>h p (mem_insert_of_mem (mem_union_left _ hp)),fun p hp=>h p (mem_insert_of_mem (mem_union_right _ hp))⟩
  · rintro ⟨he,hf⟩ p hp
    rcases mem_insert.mp hp with heq|hp
    · rw [heq]
      change 0 < (mul e f).D w t
      rw [D_mul]; exact mul_pos he.dpos hf.dpos
    · exact (mem_union.mp hp).elim (he _) (hf _)
lemma good_star_iff (e : Expr σ) (w : σ→ℝ) (t : ℝ) :
    (star e).Good w t ↔ e.Good w t ∧ e.N w t < e.D w t := by
  constructor
  · intro h
    have H:=h.dpos
    rw [D_star] at H
    exact ⟨fun p hp=>h p (mem_insert_of_mem hp),by linarith⟩
  · rintro ⟨he,H⟩ p hp
    rcases mem_insert.mp hp with heq|hp
    · rw [heq]
      change 0 < (star e).D w t
      rw [D_star]; exact sub_pos.mpr H
    · exact he _ hp

theorem origin_good (e : Expr σ) (h : e.Proper) (w : σ→ℝ) :
    e.Good w 0 ∧ 0≤e.N w 0 := by
  induction e with
  | const a ha => exact ⟨good_const a ha w _,by simpa using ha.le⟩
  | var i => exact ⟨good_var i w _,by simp⟩
  | add e f he hf =>
    obtain ⟨hE,hF⟩ := h
    have E:=he hE
    have F:=hf hF
    exact ⟨(good_add_iff _ _ _ _).mpr ⟨E.1,F.1⟩,by
      rw [N_add]; exact add_nonneg (mul_nonneg E.2 F.1.dpos.le) (mul_nonneg F.2 E.1.dpos.le)⟩
  | mul e f he hf =>
    obtain ⟨hE,hF⟩ := h
    have E:=he hE
    have F:=hf hF
    exact ⟨(good_mul_iff _ _ _ _).mpr ⟨E.1,F.1⟩,by rw [N_mul]; exact mul_nonneg E.2 F.2⟩
  | star e he =>
    obtain ⟨hE,hZ⟩:=h
    have E:=he hE
    have H : e.N w 0=0 := (N_zero _ _).trans hZ
    exact ⟨(good_star_iff _ _ _).mpr ⟨E.1,by rw [H]; exact E.1.dpos⟩,by rw [N_star]; exact E.1.dpos.le⟩

lemma num_pos {e : Expr σ} {w : σ→ℝ} {t : ℝ} (ht : 0 < t) (hw : ∀ i,0 < w i) (h : e.Good w t) :
    0 < e.N w t := by
  induction e with
  | const a ha => simpa using ha
  | var i => simpa using mul_pos ht (hw i)
  | add e f he hf =>
    obtain ⟨hE,hF⟩:=(good_add_iff _ _ _ _).mp h
    rw [N_add]; exact add_pos (mul_pos (he hE) hF.dpos) (mul_pos (hf hF) hE.dpos)
  | mul e f he hf =>
    obtain ⟨hE,hF⟩:=(good_mul_iff _ _ _ _).mp h
    rw [N_mul]; exact mul_pos (he hE) (hf hF)
  | star e he => rw [N_star]; exact ((good_star_iff _ _ _).mp h).1.dpos

lemma val_pos {e : Expr σ} {w : σ→ℝ} {t : ℝ} (ht : 0 < t) (hw : ∀ i,0 < w i) (h : e.Good w t) : 0 < e.val w t :=
  div_pos (num_pos ht hw h) h.dpos
lemma val_add {e f : Expr σ} {w : σ→ℝ} {t : ℝ} (he : e.Good w t) (hf : f.Good w t) :
    (add e f).val w t=e.val w t+f.val w t := by
  simp only [val,N_add,D_add]
  field_simp [he.dpos.ne',hf.dpos.ne']
lemma val_mul {e f : Expr σ} {w : σ→ℝ} {t : ℝ} :
    (mul e f).val w t=e.val w t*f.val w t := by simp [val,mul_div_mul_comm]
lemma val_star {e : Expr σ} {w : σ→ℝ} {t : ℝ} (h : (star e).Good w t) :
    (star e).val w t=1/(1-e.val w t) := by
  have he := ((good_star_iff _ _ _).mp h).1
  have H := ((good_star_iff _ _ _).mp h).2
  simp only [val,N_star,D_star]
  field_simp [he.dpos.ne',sub_ne_zero.mpr (ne_of_gt H)]
lemma star_child_lt_one {e : Expr σ} {w : σ→ℝ} {t : ℝ} (h : (star e).Good w t) :
    e.val w t < 1 := (div_lt_one ((good_star_iff _ _ _).mp h).1.dpos).mpr ((good_star_iff _ _ _).mp h).2

lemma val_mono {e : Expr σ} {w : σ→ℝ} (hw : ∀ i,0 < w i) {a b : ℝ} (ha : 0 < a) (hab : a≤b)
    (hA : e.Good w a) (hB : e.Good w b) : e.val w a≤e.val w b := by
  have hb:=ha.trans_le hab
  induction e with
  | const c hc => simp [val]
  | var i => simpa [val] using mul_le_mul_of_nonneg_right hab (hw i).le
  | add e f he hf =>
    obtain ⟨hae,haf⟩:=(good_add_iff _ _ _ _).mp hA
    obtain ⟨hbe,hbf⟩:=(good_add_iff _ _ _ _).mp hB
    rw [val_add hae haf,val_add hbe hbf]
    exact add_le_add (he hae hbe) (hf haf hbf)
  | mul e f he hf =>
    obtain ⟨hae,haf⟩:=(good_mul_iff _ _ _ _).mp hA
    obtain ⟨hbe,hbf⟩:=(good_mul_iff _ _ _ _).mp hB
    rw [val_mul,val_mul]
    exact mul_le_mul (he hae hbe) (hf haf hbf) (val_pos ha hw haf).le (val_pos hb hw hbe).le
  | star e he =>
    rw [val_star hA,val_star hB]
    apply div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr (star_child_lt_one hB))
    have H:=he ((good_star_iff _ _ _).mp hA).1 ((good_star_iff _ _ _).mp hB).1
    linarith

#print axioms origin_good
#print axioms val_mono
end Expr
end
end GS
