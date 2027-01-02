import Place
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FunProp
noncomputable section
open Filter Topology
namespace BL
deriving instance Fintype for Vertex
variable {m : ℕ} (hm : 2≤m)
def scaled (t : ℝ) (f : LocalF) (p : P3) : ℝ := match f with
  | .va i => t*((vs i).1*p.1+(vs i).2*p.2.1-1)+(1/2)*p.2.2
  | .av i => t*((diag i).1*p.1+(diag i).2*p.2.1-2)+(3/2)*p.2.2
  | .ab i => t*((diag i).1*p.1+(diag i).2*p.2.1-3)+(5/2)*p.2.2
  | .top => p.2.2-t*(11/10)
lemma scaled_eval (t : ℝ) (f : LocalF) (q : P3) : scaled t f (q.1,q.2.1,t*q.2.2)=t*eval f q := by
  cases f <;> simp [scaled,eval] <;> ring
def form (j : Cap (Fin m)) (f : LocalF) (t : ℝ) (p : Space) : ℝ :=
  scaled t f (along j p.1,p.2,level j p.1)
lemma on_patch (j : Cap (Fin m)) (f : LocalF) (t : ℝ) (v : LocalV) :
    form j f t (pos hm t (inCap hm j v))=t*eval f (loca v) := by
  rw [patch_local hm]
  unfold form
  rw [patch_along hm,patch_level hm]
  exact scaled_eval t f (loca v)
lemma form_zero_neg (j : Cap (Fin m)) (f : LocalF) (w : Vertex (Fin m)) (hw : w∉Set.range (inCap hm j)) :
    form j f 0 (pos hm 0 w)<0 := by
  have h := level_outside_zero hm j w hw
  cases f <;> simp [form,scaled] <;> linarith
lemma pos_cont (w : Vertex (Fin m)) : Continuous (fun t : ℝ => pos hm t w) := by
  cases w <;> simp only [pos,patch] <;> fun_prop
lemma level_cont (j : Cap (Fin m)) : Continuous (level j) := by
  unfold level baseLevel; split <;> fun_prop
lemma along_cont (j : Cap (Fin m)) : Continuous (along j) := by
  unfold along; split <;> fun_prop
lemma form_cont (j : Cap (Fin m)) (f : LocalF) (w : Vertex (Fin m)) :
    Continuous (fun t : ℝ=>form j f t (pos hm t w)) := by
  have A := (along_cont j).comp (pos_cont hm w).fst
  have B := (pos_cont hm w).snd
  have C := (level_cont j).comp (pos_cont hm w).fst
  cases f <;> simp only [form,scaled] <;> change Continuous _ <;> fun_prop
lemma outside_eventually (j : Cap (Fin m)) (f : LocalF) (w : Vertex (Fin m)) (hw : w∉Set.range (inCap hm j)) :
    ∀ᶠ t : ℝ in 𝓝 0, form j f t (pos hm t w)<0 := by
  exact (form_cont hm j f w).continuousAt.eventually (gt_mem_nhds (form_zero_neg hm j f w hw))
lemma positive_shallow : ∃ t : ℝ, 0<t ∧ ∀ j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0 := by
  have H : ∀ᶠ t : ℝ in 𝓝 0, ∀ j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0 := by
    apply eventually_all.mpr; intro j
    apply eventually_all.mpr; intro f
    apply eventually_all.mpr; intro w
    by_cases hw : w∉Set.range (inCap hm j)
    · exact (outside_eventually hm j f w hw).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hw h)
  have H' := H.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have Hpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hh⟩ := (Hpos.and H').exists
  exact ⟨t,ht,hh⟩
/-- The asserted local face on the global vertex set. -/
def faceVerts (j : Cap (Fin m)) (f : LocalF) : Set (Vertex (Fin m)) := inCap hm j '' (localFace f : Set LocalV)
lemma global_support (t : ℝ) (ht : 0<t)
    (outside : ∀ j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0)
    (j : Cap (Fin m)) (f : LocalF) (w : Vertex (Fin m)) :
    form j f t (pos hm t w)≤0 ∧ (form j f t (pos hm t w)=0 ↔ w∈faceVerts hm j f) := by
  by_cases hw : w∈Set.range (inCap hm j)
  · obtain ⟨u,rfl⟩ := hw
    rw [on_patch hm]
    have h := local_support f u
    constructor
    · exact mul_nonpos_of_nonneg_of_nonpos ht.le h.1
    · rw [mul_eq_zero,or_iff_right ht.ne',h.2]
      constructor
      · intro hu; exact ⟨u,hu,rfl⟩
      · rintro ⟨v,hv,he⟩
        have e : eval f (loca v)=0 := (local_support f v).2.mpr hv
        have e' : t * eval f (loca v)=t*eval f (loca u) := by rw [←on_patch hm,←on_patch hm,he]
        exact h.2.mp (by rw [e,mul_zero] at e'; exact (mul_eq_zero.mp e'.symm).resolve_left ht.ne')
  · have h := outside j f w hw
    exact ⟨h.le, Iff.intro (fun h0 => False.elim (h.ne h0)) (fun ⟨u,_,e⟩ => False.elim (hw ⟨u,e⟩))⟩
end BL
