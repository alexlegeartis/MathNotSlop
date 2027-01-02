import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Polynomial Finset
namespace Edmonds
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev WMat (I : Type*) := I → I → ℝ
def AutoW (W : WMat I) (σ : Equiv.Perm I) : Prop :=
  ∀ i j,W (σ i) (σ j)=W i j
def M (I : Type*) [Fintype I] := Fintype.card (I × I)
def P (I : Type*) [Fintype I] [DecidableEq I] := Fintype.card (Equiv.Perm I)
def wvec (W : WMat I) (σ : Equiv.Perm I) (k : Fin (M I)) : ℝ :=
  let ab := (Fintype.equivFin (I × I)).symm k
  W (σ ab.1) (σ ab.2)
def enc (W : WMat I) (σ : Equiv.Perm I) (t : ℝ) : ℝ :=
  ∑ k : Fin (M I), wvec W σ k * t^(k:ℕ)
def bperm (b i : I) : Finset (Equiv.Perm I) := univ.filter (fun σ => σ b=i)
def orbitPoly (W : WMat I) (b i : I) (t : ℝ) : ℝ[X] :=
  ∏ σ ∈ bperm b i, (X + C (enc W σ t))
abbrev Test (I : Type*) [Fintype I] [DecidableEq I] :=
  Fin (P I*M I+1) × Fin (P I+1)
def feat (W : WMat I) (b i : I) (a : Test I) : ℝ :=
  ∏ σ ∈ bperm b i, (((a.2:ℕ):ℝ)+enc W σ ((a.1:ℕ):ℝ))
lemma enc_eval (W : WMat I) (σ : Equiv.Perm I) (t : ℝ) :
    (Polynomial.ofFn (M I) (wvec W σ)).eval t=enc W σ t := by
  rw [Polynomial.ofFn_eq_sum_monomial]
  change (evalRingHom t) (∑ k : Fin (M I), monomial k (wvec W σ k))=enc W σ t
  rw [map_sum]
  simp [enc]
lemma mem_bperm {σ : Equiv.Perm I} {b i : I} : σ∈bperm b i ↔ σ b=i := by simp [bperm]
lemma card_bperm (b i : I) : (bperm b i).card≤P I := by
  unfold bperm P
  exact (card_filter_le _ _).trans_eq card_univ
lemma orbit_degree (W : WMat I) (b i : I) (t : ℝ) : (orbitPoly W b i t).natDegree≤P I := by
  unfold orbitPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ σ∈bperm b i, 1 := sum_le_sum fun σ _ => (natDegree_add_le _ _).trans (by simp)
    _ = (bperm b i).card := by simp
    _ ≤ P I := card_bperm b i
lemma feat_eval (W : WMat I) (b i : I) (a : Test I) :
    (orbitPoly W b i ((a.1:ℕ):ℝ)).eval ((a.2:ℕ):ℝ)=feat W b i a := by
  simp only [orbitPoly,feat,eval_prod,eval_add,eval_X,eval_C]
def grid (N : ℕ) : Finset ℝ := (range N).image fun n:ℕ => (n:ℝ)
lemma grid_card (N : ℕ) : (grid N).card=N := by
  unfold grid
  rw [card_image_of_injective _ Nat.cast_injective]
  simp
lemma grid_mem {x : ℝ} {N : ℕ} : x∈grid N ↔ ∃ k : Fin N, x=(k:ℕ) := by
  simp only [grid,mem_image,mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩; exact ⟨⟨k,hk⟩,rfl⟩
  · rintro ⟨k,rfl⟩; exact ⟨k,k.isLt,rfl⟩
lemma poly_grid {p q : ℝ[X]} {N : ℕ} (hp : p.natDegree≤N) (hq : q.natDegree≤N)
    (h : ∀ a : Fin (N+1), p.eval ((a:ℕ):ℝ)=q.eval ((a:ℕ):ℝ)) : p=q := by
  by_contra hn
  have hn0 : p-q≠0 := sub_ne_zero.mpr hn
  have hsub : (grid (N+1)).val ⊆ (p-q).roots := by
    intro x hx
    have H := (grid_mem.mp (show x ∈ grid (N+1) from hx))
    obtain ⟨k,rfl⟩ := H
    exact (mem_roots hn0).mpr (by simp [Polynomial.IsRoot,h k])
  have hd := card_le_degree_of_subset_roots hsub
  rw [grid_card] at hd
  have hh := natDegree_sub_le p q
  omega
lemma orbit_equal {W : WMat I} {b i j : I} (h : ∀ a,feat W b i a=feat W b j a)
    (t : Fin (P I*M I+1)) :
    orbitPoly W b i ((t:ℕ):ℝ)=orbitPoly W b j ((t:ℕ):ℝ) := by
  apply poly_grid (orbit_degree ..) (orbit_degree ..)
  intro r
  exact (feat_eval W b i (t,r)).trans ((h (t,r)).trans (feat_eval W b j (t,r)).symm)
lemma project_match {W : WMat I} {b i j : I} (h : ∀ a,feat W b i a=feat W b j a)
    {σ : Equiv.Perm I} (hσ : σ b=i) (t : Fin (P I*M I+1)) :
    ∃ τ : Equiv.Perm I, τ b=j ∧ enc W σ ((t:ℕ):ℝ)=enc W τ ((t:ℕ):ℝ) := by
  let x := -enc W σ ((t:ℕ):ℝ)
  have H := congrArg (Polynomial.eval x) (orbit_equal h t)
  simp only [orbitPoly,eval_prod,eval_add,eval_X,eval_C] at H
  have h0 : ∏ τ∈bperm b i, (x+enc W τ ((t:ℕ):ℝ))=0 := by
    apply prod_eq_zero (mem_bperm.mpr hσ)
    simp [x]
  rw [h0] at H
  obtain ⟨τ,hτ,he⟩ := prod_eq_zero_iff.mp H.symm
  exact ⟨τ,mem_bperm.mp hτ,by dsimp [x] at he; linarith⟩
lemma exact_match {W : WMat I} {b i j : I} (h : ∀ a,feat W b i a=feat W b j a)
    {σ : Equiv.Perm I} (hσ : σ b=i) :
    ∃ τ : Equiv.Perm I, τ b=j ∧ wvec W σ=wvec W τ := by
  classical
  by_contra! H
  let d (τ : Equiv.Perm I) := Polynomial.ofFn (M I) (wvec W σ)-Polynomial.ofFn (M I) (wvec W τ)
  have hM : 1≤M I := Fintype.card_pos
  have hn τ (ht : τ∈bperm b j) : d τ≠0 := by
    apply sub_ne_zero.mpr
    exact fun e=>H τ (mem_bperm.mp ht) (Polynomial.injective_ofFn _ e)
  have hd (τ : Equiv.Perm I) : (d τ).natDegree≤M I := by
    unfold d
    exact (natDegree_sub_le _ _).trans (max_le (Polynomial.ofFn_natDegree_lt hM _).le (Polynomial.ofFn_natDegree_lt hM _).le)
  let roots := (bperm b j).biUnion fun τ => (d τ).roots.toFinset
  have hcard : roots.card≤P I*M I := by
    unfold roots
    refine (card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ τ∈bperm b j, M I := sum_le_sum fun τ _ =>
         (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hd τ))
      _ = (bperm b j).card*M I := by simp
      _ ≤ P I*M I := Nat.mul_le_mul_right _ (card_bperm b j)
  have hsub : grid (P I*M I+1) ⊆ roots := by
    intro x hx
    obtain ⟨t,rfl⟩ := grid_mem.mp hx
    obtain ⟨τ,hτ,hE⟩ := project_match h hσ t
    refine mem_biUnion.mpr ⟨τ,mem_bperm.mpr hτ,?_⟩
    rw [Multiset.mem_toFinset,mem_roots (hn τ (mem_bperm.mpr hτ))]
    simp only [Polynomial.IsRoot,d,eval_sub,enc_eval,hE,sub_self]
  have hc := card_le_card hsub
  rw [grid_card] at hc
  omega
lemma feat_sep {W : WMat I} {b i j : I} (h : ∀ a,feat W b i a=feat W b j a) :
    ∃ e : Equiv.Perm I, e i=j ∧ AutoW W e := by
  let σ : Equiv.Perm I := Equiv.swap b i
  have hs : σ b=i := Equiv.swap_apply_left _ _
  obtain ⟨τ,ht,hE⟩ := exact_match h hs
  refine ⟨σ.symm.trans τ,by simp [← hs,ht],?_⟩
  intro u v
  have H := congrFun hE (Fintype.equivFin (I×I) (σ.symm u,σ.symm v))
  simpa [wvec,Equiv.trans_apply] using H.symm
lemma feat_relabel (W : WMat I) (b i : I) (a : Test I) (e : Equiv.Perm I) :
    feat (fun u v=>W (e u) (e v)) b i a=feat W b (e i) a := by
  classical
  unfold feat
  apply prod_bij (fun σ _=>σ.trans e)
  · intro σ hσ
    rw [mem_bperm] at hσ ⊢
    simp [hσ]
  · intro σ hσ τ hτ h
    ext x
    exact e.injective (congrFun (congrArg (fun z : Equiv.Perm I => (z : I→I)) h) x)
  · intro τ hτ
    refine ⟨τ.trans e.symm,mem_bperm.mpr ?_,?_⟩
    · simp [mem_bperm.mp hτ]
    · ext x; simp
  · intro σ hσ
    rfl
lemma feat_orbit {W : WMat I} {i j b : I} {e : Equiv.Perm I} (he : AutoW W e) (hij : e i=j) (a : Test I) :
    feat W b i a=feat W b j a := by
  have H : (fun u v=>W (e u) (e v))=W := by ext u v; exact he u v
  simpa only [H,hij] using feat_relabel W b i a e
lemma feat_nonneg {W : WMat I} (hW : ∀ i j,0≤W i j) (b i : I) (a : Test I) : 0≤feat W b i a := by
  unfold feat
  refine prod_nonneg fun σ _=>add_nonneg (by positivity) ?_
  unfold enc
  exact sum_nonneg fun k _=>mul_nonneg (hW _ _) (by positivity)
end
end Edmonds
