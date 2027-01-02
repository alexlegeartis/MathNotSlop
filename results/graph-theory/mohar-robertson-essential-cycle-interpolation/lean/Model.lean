import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace Interp
noncomputable section
abbrev K := ZMod 2
abbrev Pairing (X : Type*) [AddCommGroup X] [Module K X] := X →ₗ[K] (X →ₗ[K] K)
abbrev Dart (E : Type*) := E × Bool
structure Graph (V E : Type*) where
  atv : Dart E → V

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
def incident (G : Graph V E) (v : V) : Finset (Dart E) :=
  Finset.univ.filter (fun d => G.atv d=v)
def boundary (G : Graph V E) : (E → K) →ₗ[K] (V → K) where
  toFun x v := ∑ d ∈ incident G v, x d.1
  map_add' x y := by ext v; simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by ext v; simp [Pi.smul_apply, Finset.mul_sum, smul_eq_mul]
abbrev Cyc (G : Graph V E) := LinearMap.ker (boundary G)
def ec (G : Graph V E) (e : E) : Cyc G →ₗ[K] K :=
  (LinearMap.proj e).comp (Cyc G).subtype
def ell (G : Graph V E) (d : Dart E) : Cyc G →ₗ[K] K := ec G d.1
@[simp] lemma ec_apply (G : Graph V E) (e : E) (x : Cyc G) : ec G e x = x.val e := rfl
@[simp] lemma ell_apply (G : Graph V E) (d : Dart E) (x : Cyc G) : ell G d x = x.val d.1 := rfl
lemma conservation (G : Graph V E) (v : V) : ∑ d ∈ incident G v,ell G d = 0 := by
  ext x
  have H := LinearMap.mem_ker.mp x.property
  have H' := congrFun H v
  simpa [boundary] using H'
def Valid (G : Graph V E) (v : V) (L : List (Dart E)) : Prop :=
  L.Nodup ∧ ∀ d, d ∈ L ↔ G.atv d=v
structure Rotation (G : Graph V E) where
  lists : V → List (Dart E)
  valid : ∀ v, Valid G v (lists v)
lemma valid_perm {G : Graph V E} {v : V} {L M : List (Dart E)} (h : Valid G v L)
    (p : L.Perm M) : Valid G v M :=
  ⟨p.nodup_iff.mp h.1,fun d => (p.mem_iff).symm.trans (h.2 d)⟩
lemma valid_tofinset {G : Graph V E} {v : V} {L : List (Dart E)} (h : Valid G v L) :
    L.toFinset = incident G v := by
  ext d
  simp [incident,h.2 d]
lemma valid_lists_perm {G : Graph V E} {v : V} {L M : List (Dart E)}
    (h : Valid G v L) (g : Valid G v M) : L.Perm M := by
  apply List.perm_of_nodup_nodup_toFinset_eq h.1 g.1
  rw [valid_tofinset h,valid_tofinset g]
def edit {G : Graph V E} (R : Rotation G) (v : V) (L : List (Dart E))
    (h : Valid G v L) : Rotation G where
  lists := Function.update R.lists v L
  valid w := by
    by_cases H : w=v
    · subst w; simpa using h
    · simpa [Function.update_of_ne H] using R.valid w
@[simp] lemma edit_here {G : Graph V E} (R : Rotation G) (v : V) (L : List (Dart E)) (h : Valid G v L) :
    (edit R v L h).lists v=L := Function.update_self ..
lemma edit_else {G : Graph V E} (R : Rotation G) (v w : V) (L : List (Dart E)) (h : Valid G v L) (ne : w≠v) :
    (edit R v L h).lists w=R.lists w := Function.update_of_ne ne ..
lemma rotation_ext {G : Graph V E} {R S : Rotation G} (h : R.lists=S.lists) : R=S := by
  cases R; cases S; congr
lemma rotation_exists (G : Graph V E) : Nonempty (Rotation G) := by
  classical
  refine ⟨⟨fun v => (incident G v).toList,?_⟩⟩
  intro v
  refine ⟨Finset.nodup_toList _,fun d => ?_⟩
  simp [incident]

section Local
variable {X D : Type*} [AddCommGroup X] [Module K X]
def outer (u v : X →ₗ[K] K) : Pairing X := u.smulRight v
@[simp] lemma outer_apply (u v : X →ₗ[K] K) (x y : X) : outer u v x y = u x * v y := by simp [outer]
def tot (e : D → X →ₗ[K] K) (L : List D) : X →ₗ[K] K := (L.map e).sum
@[simp] lemma tot_nil (e : D → X →ₗ[K] K) : tot e []=0 := rfl
@[simp] lemma tot_cons (e : D → X →ₗ[K] K) (a : D) (L : List D) : tot e (a::L)=e a+tot e L := rfl
@[simp] lemma tot_append (e : D → X →ₗ[K] K) (L M : List D) :
    tot e (L++M)=tot e L+tot e M := by simp [tot,List.sum_append]
lemma tot_perm (e : D → X →ₗ[K] K) {L M : List D} (h : L.Perm M) :
    tot e L=tot e M := (h.map e).sum_eq
def localQ (e : D → X →ₗ[K] K) : List D → Pairing X
  | [] => 0
  | a::L => outer (e a) (tot e L) + localQ e L
@[simp] lemma local_nil (e : D → X →ₗ[K] K) : localQ e []=0 := rfl
@[simp] lemma local_cons (e : D → X →ₗ[K] K) (a : D) (L : List D) :
    localQ e (a::L)=outer (e a) (tot e L)+localQ e L := rfl
lemma local_append (e : D → X →ₗ[K] K) (L M : List D) :
    localQ e (L++M)=localQ e L+localQ e M+outer (tot e L) (tot e M) := by
  induction L with
  | nil => ext x y; simp
  | cons a L ih => ext x y; simp [ih]; ring
lemma two_cancel (u : X→ₗ[K] K) : u+u=0 := by ext x; exact CharTwo.add_self_eq_zero _
lemma two_cancel_form (B : Pairing X) : B+B=0 := by ext x y; exact CharTwo.add_self_eq_zero _
lemma local_swap (e : D → X →ₗ[K] K) (P L : List D) (a b : D) :
    localQ e (P++b::a::L)=localQ e (P++a::b::L)+outer (e a) (e b)+outer (e b) (e a) := by
  rw [local_append,local_append]
  ext x y
  simp only [LinearMap.add_apply,outer_apply,tot_cons,local_cons]
  have z : e a x*e b y + e a x*e b y=0 := CharTwo.add_self_eq_zero _
  ring_nf
  rw [show (2:K)=0 from CharTwo.two_eq_zero] <;> ring
lemma local_shift (e : D → X →ₗ[K] K) (L M : List D) (h : tot e (L++M)=0) :
    localQ e (L++M)=localQ e (M++L) := by
  have E : tot e L=tot e M := by
    rw [tot_append] at h
    rw [← ZModModule.neg_eq_self (tot e M)]
    exact eq_neg_of_add_eq_zero_left h
  rw [local_append,local_append,E]
  abel
lemma tot_zero_eval (e : D → X →ₗ[K] K) (c : X) (L : List D)
    (h : ∀ a ∈ L, e a c=0) : tot e L c=0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [tot_cons,LinearMap.add_apply,h a (by simp),ih (fun d hd=>h d (by simp [hd])),zero_add]
lemma local_zero_eval (e : D → X →ₗ[K] K) (c : X) (L : List D)
    (h : ∀ a ∈ L, e a c=0) : localQ e L c=0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    ext y
    simp [h a (by simp),ih (fun d hd=>h d (by simp [hd]))]
end Local
lemma local_total (G : Graph V E) (R : Rotation G) (v : V) :
    tot (ell G) (R.lists v)=0 := by
  rw [tot,← List.sum_toFinset (ell G) (R.valid v).1,valid_tofinset (R.valid v)]
  exact conservation G v
def B (G : Graph V E) (R : Rotation G) : Pairing (Cyc G) :=
  (∑ v, localQ (ell G) (R.lists v)) + ∑ e, outer (ec G e) (ec G e)
lemma B_edit {G : Graph V E} (R : Rotation G) (v : V) (L : List (Dart E))
    (h : Valid G v L) :
    B G (edit R v L h) = B G R + (localQ (ell G) L - localQ (ell G) (R.lists v)) := by
  unfold B
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have he : (∑ w ∈ Finset.univ.erase v,localQ (ell G) ((edit R v L h).lists w)) =
      ∑ w ∈ Finset.univ.erase v,localQ (ell G) (R.lists w) := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [edit_else R v w L h (Finset.ne_of_mem_erase hw)]
  rw [he,edit_here]
  abel
end
end Interp
