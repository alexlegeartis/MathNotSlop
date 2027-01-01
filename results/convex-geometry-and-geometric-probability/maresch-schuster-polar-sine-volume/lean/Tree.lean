import Sums
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.BilinearMap
open scoped BigOperators
namespace MS
noncomputable section

structure Frame (S H : Type) [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H] where
  w : S→ℝ
  u : S→H
  mass : ℝ
  nonneg : ∀ s,0≤w s
  unit : ∀ s,‖u s‖=1
  total : ∑ s,w s=mass
  quad : ∀ f : H→ₗ[ℝ] ℝ, (∀ x, |f x|≤‖x‖) → ∑ s,w s*(f (u s))^2≤1

structure Bilin (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  map : H→ₗ[ℝ] H→ₗ[ℝ] ℝ
  bound : ∀ x y, |map x y|≤‖x‖*‖y‖

structure MultiGraph where
  vertices : Finset ℕ
  edges : Finset ℕ
  src : ℕ→ℕ
  dst : ℕ→ℕ
  mem_src : ∀ e∈edges,src e∈vertices
  mem_dst : ∀ e∈edges,dst e∈vertices

def MultiGraph.connects (G : MultiGraph) (e v t : ℕ) : Prop :=
  (G.src e=v ∧ G.dst e=t) ∨ (G.src e=t ∧ G.dst e=v)

/-- Rooted tree in leaf-removal order. There is one edge per nonroot vertex;
    it joins the current leaf to root or to a later vertex. -/
inductive Tree (G : MultiGraph) (r : ℕ) : List ℕ→Finset ℕ→Prop
  | nil : Tree G r [] ∅
  | cons {v e t : ℕ} {l : List ℕ} {T : Finset ℕ} :
      Tree G r l T → v≠r → v∉l → e∈G.edges → e∉T →
      G.connects e v t → (t=r ∨ t∈l) → Tree G r (v::l) (insert e T)

lemma Tree.subset {G : MultiGraph} {r : ℕ} {l : List ℕ} {T : Finset ℕ} (h : Tree G r l T) : T⊆G.edges := by
  induction h with
  | nil => simp
  | cons h hvr hvl he hT hconn ht ih => exact Finset.insert_subset he ih
lemma Tree.endpoints {G : MultiGraph} {r : ℕ} {l : List ℕ} {T : Finset ℕ} (h : Tree G r l T) :
    ∀ e∈T,(G.src e=r ∨ G.src e∈l) ∧ (G.dst e=r ∨ G.dst e∈l) := by
  induction h with
  | nil => simp
  | @cons v e t l T h hvr hvl he hT hconn ht ih =>
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · rcases hconn with ⟨hl,hr⟩|⟨hl,hr⟩
      · rw [hl,hr]; exact ⟨Or.inr (by simp),ht.imp_right (by simp_all)⟩
      · rw [hl,hr]; exact ⟨ht.imp_right (by simp_all),Or.inr (by simp)⟩
    · obtain ⟨hx,hy⟩ := ih f hf
      exact ⟨hx.imp_right (by simp_all),hy.imp_right (by simp_all)⟩

variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H) (G : MultiGraph) (K : ℕ→Bilin H) (r : ℕ)
-- Distinct vectors can be assigned at every incidence of the anchor.
variable (b : ℕ→Bool→H)
def pt (v e : ℕ) (side : Bool) (a : ℕ→S) : H := if v=r then b e side else F.u (a v)
def ef (e : ℕ) : Fun S ℕ := fun a => (K e).map (pt F r b (G.src e) e false a) (pt F r b (G.dst e) e true a)
def prod (T : Finset ℕ) : Fun S ℕ := fun a => ∏ e∈T,ef F G K r b e a
lemma pt_bound (hb : ∀ e s,‖b e s‖≤1) (v e : ℕ) (side : Bool) (a : ℕ→S) : ‖pt F r b v e side a‖≤1 := by
  unfold pt; split <;> simp [hb,F.unit]
lemma pt_update {v t : ℕ} (h : t≠v) (e : ℕ) (side : Bool) (a : ℕ→S) (s : S) :
    pt F r b t e side (Function.update a v s)=pt F r b t e side a := by
  simp [pt,Function.update_of_ne h]
lemma pt_update_self {v : ℕ} (h : v≠r) (e : ℕ) (side : Bool) (a : ℕ→S) (s : S) :
    pt F r b v e side (Function.update a v s)=F.u s := by simp [pt,h]
lemma ef_bound (hb : ∀ e s,‖b e s‖≤1) (e : ℕ) (a : ℕ→S) : |ef F G K r b e a|≤1 := by
  unfold ef
  exact ((K e).bound _ _).trans (mul_le_one₀ (pt_bound F r b hb ..) (norm_nonneg _) (pt_bound F r b hb ..))
lemma prod_bound (hb : ∀ e s,‖b e s‖≤1) (T : Finset ℕ) (a : ℕ→S) : |prod F G K r b T a|≤1 := by
  unfold prod
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun e _=>ef_bound F G K r b hb e a)).trans (by simp)
lemma ef_indep {e v : ℕ} (h1 : G.src e≠v) (h2 : G.dst e≠v) : Indep v (ef F G K r b e) := by
  intro a s; simp only [ef,pt_update F r b h1,pt_update F r b h2]
lemma prod_indep {T : Finset ℕ} {v : ℕ} (h : ∀ e∈T,G.src e≠v ∧ G.dst e≠v) : Indep v (prod F G K r b T) := by
  intro a s; unfold prod
  exact Finset.prod_congr rfl fun e he=>(ef_indep F G K r b (h e he).1 (h e he).2) a s
lemma prod_sq_indep {T : Finset ℕ} {v : ℕ} (h : ∀ e∈T,G.src e≠v ∧ G.dst e≠v) :
    Indep v (fun a=>prod F G K r b T a ^ 2) := by
  intro a s; change prod F G K r b T (Function.update a v s)^2 = prod F G K r b T a^2; rw [(prod_indep F G K r b h) a s]

lemma edge_square (hb : ∀ e s,‖b e s‖≤1) {v e t : ℕ} (hv : v≠r) (ht : t≠v)
    (hc : G.connects e v t) (a : ℕ→S) : avg F.w v (fun a=>ef F G K r b e a ^ 2) a≤1 := by
  rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
  · unfold avg ef
    simp only [h1,h2,pt_update_self F r b hv,pt_update F r b ht]
    let L : H→ₗ[ℝ] ℝ := ((K e).map).flip (pt F r b t e true a)
    have hL (x : H) : |L x|≤‖x‖ := by
      change |(K e).map x (pt F r b t e true a)|≤‖x‖
      exact ((K e).bound ..).trans (by nlinarith [mul_le_mul_of_nonneg_left (pt_bound F r b hb t e true a) (norm_nonneg x)])
    exact F.quad L hL
  · unfold avg ef
    simp only [h1,h2,pt_update_self F r b hv,pt_update F r b ht]
    let L := (K e).map (pt F r b t e false a)
    have hL (x : H) : |L x|≤‖x‖ := by
      exact ((K e).bound ..).trans (by nlinarith [mul_le_mul_of_nonneg_right (pt_bound F r b hb t e false a) (norm_nonneg x)])
    exact F.quad L hL

theorem tree_square (hb : ∀ e s,‖b e s‖≤1) {l : List ℕ} {T : Finset ℕ} (h : Tree G r l T) :
    ∀ a, integrate F.w l (fun a=>prod F G K r b T a ^ 2) a≤1 := by
  induction h with
  | nil => intro a; simp [integrate,prod]
  | @cons v e t l T h hvr hvl he hT hc ht ih =>
    have htne : t≠v := by rcases ht with rfl|ht; exact hvr.symm; exact fun heq=>hvl (heq ▸ ht)
    have hind : Indep v (fun a=>prod F G K r b T a ^ 2) := by
      apply prod_sq_indep F G K r b
      intro f hf
      have hx := h.endpoints f hf
      exact ⟨fun heq=>by rcases hx.1 with h|h; exact hvr (heq.symm.trans h); exact hvl (heq ▸ h),
        fun heq=>by rcases hx.2 with h|h; exact hvr (heq.symm.trans h); exact hvl (heq ▸ h)⟩
    have hprod : (fun a => prod F G K r b (insert e T) a ^ 2) =
        (fun a => ef F G K r b e a ^ 2) * (fun a => prod F G K r b T a ^ 2) := by
      funext a
      simp [prod,Finset.prod_insert hT,mul_pow,Pi.mul_apply]
    have havg : ∀ a, avg F.w v (fun a=>prod F G K r b (insert e T) a ^ 2) a ≤ prod F G K r b T a ^ 2 := by
      intro a
      rw [hprod,avg_mul_indep F.w v _ _ hind]
      change avg F.w v (fun a=>ef F G K r b e a^2) a * _ ≤ _
      simpa using mul_le_mul_of_nonneg_right (edge_square F G K r b hb hvr htne hc a) (sq_nonneg (prod F G K r b T a))
    intro a
    change integrate F.w l (avg F.w v (fun a=>prod F G K r b (insert e T) a^2)) a≤1
    exact (int_mono F.w F.nonneg l havg a).trans (ih a)

end
end MS
