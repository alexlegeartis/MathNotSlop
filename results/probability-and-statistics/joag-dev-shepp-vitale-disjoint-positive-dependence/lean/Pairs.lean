import Coupling
namespace Joag
open Finset
def pairEvent (i j : Fin 4) (isOr : Bool) (x : Ω) : Bool :=
  if isOr then x i || x j else x i && x j
noncomputable def pairF (i j : Fin 4) (isOr : Bool) : Ω → ℝ := ind (pairEvent i j isOr)
def Distinct (i j k l : Fin 4) : Prop :=
  i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l
instance (i j k l : Fin 4) : Decidable (Distinct i j k l) := by unfold Distinct; infer_instance
def pairNum (i j k l : Fin 4) (b c : Bool) : ℤ :=
  11*(mass (fun x => pairEvent i j b x && pairEvent k l c x) : ℤ) -
    (mass (pairEvent i j b) : ℤ)*(mass (pairEvent k l c) : ℤ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pair_int : ∀ (i j k l : Fin 4) (b c : Bool),
    Distinct i j k l → 0 ≤ pairNum i j k l b c := by decide +kernel
/-- Precisely the original three covariance matrices, flattened in row-major
    order with AND=false, OR=true. -/
def table (i j k l : Fin 4) : List ℤ :=
  [pairNum i j k l false false, pairNum i j k l false true,
    pairNum i j k l true false, pairNum i j k l true true]
set_option maxRecDepth 10000 in
theorem exact_tables : table 0 1 2 3 = [17,1,12,13] ∧
  table 0 2 1 3 = [13,5,4,10] ∧ table 0 3 1 2 = [17,1,12,13] := by decide +kernel
lemma pair_cov (i j k l : Fin 4) (b c : Bool) (h : Distinct i j k l) :
    0 ≤ C (pairF i j b) (pairF k l c) := by
  rw [pairF,pairF,C_ind]
  have H := pair_int i j k l b c h
  unfold pairNum at H
  exact_mod_cast H
lemma bool_pair_mono : ∀ a b c d isOr : Bool, a≤c → b≤d →
  (if isOr then a || b else a && b) ≤ (if isOr then c || d else c && d) := by decide
lemma pair_mono (i j : Fin 4) (b : Bool) : Monotone (pairF i j b) := by
  intro x y h
  apply bit_mono
  exact bool_pair_mono (x i) (x j) (y i) (y j) b (h i) (h j)
lemma pair_dep (i j : Fin 4) (b : Bool) : Depends {i,j} (pairF i j b) := by
  intro x y h
  simp only [pairF,ind,pairEvent]
  rw [h i (by simp),h j (by simp)]
def place (i j : Fin 4) (a b : Bool) : Ω := fun k =>
  if k=i then a else if k=j then b else false
lemma place_i (i j : Fin 4) (a b : Bool) : place i j a b i = a := by simp [place]
lemma place_j (i j : Fin 4) (hne : i≠j) (a b : Bool) : place i j a b j=b := by simp [place,Ne.symm hne]
lemma place_mono (i j : Fin 4) {a b c d : Bool} (ha : a≤c) (hb : b≤d) :
    place i j a b ≤ place i j c d := by
  intro k
  unfold place
  split_ifs
  · exact ha
  · exact hb
  · exact le_rfl

/-- Two-bit layer cake: after ordering the two middle values, the varying
    part is a nonnegative combination of OR, one bit, and AND. -/
lemma pair_of_basis {i j : Fin 4} (hne : i≠j) {f g : Ω → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hd : Depends {i,j} f)
    (hand : 0 ≤ C (pairF i j false) g) (hor : 0 ≤ C (pairF i j true) g) :
    0 ≤ C f g := by
  let a := f (place i j false false)
  let b := f (place i j true false)
  let c := f (place i j false true)
  let d := f (place i j true true)
  have ab : a≤b := hf (place_mono i j (by decide) (by decide))
  have ac : a≤c := hf (place_mono i j (by decide) (by decide))
  have bd : b≤d := hf (place_mono i j (by decide) (by decide))
  have cd : c≤d := hf (place_mono i j (by decide) (by decide))
  have project (x : Ω) : f x = f (place i j (x i) (x j)) := by
    apply hd
    intro k hk
    simp at hk
    rcases hk with rfl|rfl
    · simp [place]
    · simp [place,Ne.symm hne]
  rcases le_total b c with hbc|hcb
  · have E : f = fun x => a + ((b-a)*pairF i j true x +
                           (c-b)*X j x + (d-c)*pairF i j false x) := by
      funext x
      rw [project x]
      cases h1:x i <;> cases h2:x j <;>
        simp [h1,h2,a,b,c,d,pairF,pairEvent,ind,bit,X] <;> ring
    rw [E]
    simp only [C_add,C_const,C_scale,zero_add]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ab) hor)
      (mul_nonneg (sub_nonneg.mpr hbc) (singleton_basis j g hg)))
      (mul_nonneg (sub_nonneg.mpr cd) hand)
  · have E : f = fun x => a + ((c-a)*pairF i j true x +
                           (b-c)*X i x + (d-b)*pairF i j false x) := by
      funext x
      rw [project x]
      cases h1:x i <;> cases h2:x j <;>
        simp [h1,h2,a,b,c,d,pairF,pairEvent,ind,bit,X] <;> ring
    rw [E]
    simp only [C_add,C_const,C_scale,zero_add]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ac) hor)
      (mul_nonneg (sub_nonneg.mpr hcb) (singleton_basis i g hg)))
      (mul_nonneg (sub_nonneg.mpr bd) hand)
theorem pair_pair {i j k l : Fin 4} (h : Distinct i j k l)
    {f g : Ω→ℝ} (hf : Monotone f) (hg : Monotone g)
    (df : Depends {i,j} f) (dg : Depends {k,l} g) : 0 ≤ C f g := by
  have H (b : Bool) : 0 ≤ C (pairF i j b) g := by
    rw [C_symm]
    apply pair_of_basis h.2.2.2.2.2 hg (pair_mono i j b) dg
    · rw [C_symm]
      exact pair_cov i j k l b false h
    · rw [C_symm]
      exact pair_cov i j k l b true h
  exact pair_of_basis h.1 hf hg df (H false) (H true)

lemma singleton_dep {i : Fin 4} {f g : Ω → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hd : Depends {i} f) : 0 ≤ C f g := by
  let a := f (fun _=>false)
  let b := f (fun _=>true)
  have hab : a≤b := hf (by intro k; change false ≤ true; decide)
  have E : f = fun x => a+(b-a)*X i x := by
    funext x
    cases hx:x i with
    | false =>
      have H : f x = a := hd x (fun _ => false) (by simp [hx])
      simp [H,X,bit,hx]
    | true =>
      have H : f x = b := hd x (fun _ => true) (by simp [hx])
      simp [H,X,bit,hx]
  rw [E]
  simp only [C_add,C_const,C_scale,zero_add]
  exact mul_nonneg (sub_nonneg.mpr hab) (singleton_basis i g hg)
end Joag
