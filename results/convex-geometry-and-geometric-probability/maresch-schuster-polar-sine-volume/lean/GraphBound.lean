import Contract
open scoped BigOperators
namespace MS
noncomputable section
open Finset
variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H)

lemma goodcut_not_root {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) : r∉B :=
  fun hr=>(mem_erase.mp (h.1 hr)).1 rfl
lemma goodcut_sub {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) : B⊆G.vertices := h.1.trans (erase_subset _ _)
lemma goodcut_card {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) :
    B.card<(G.vertices.erase r).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.1,h.2.2.1⟩)
lemma goodcut_out_sub {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) :
    (G.vertices\B).erase r ⊂ G.vertices.erase r := by
  have hsub : (G.vertices\B).erase r⊆G.vertices.erase r := erase_subset_erase _ sdiff_subset
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro he
  obtain ⟨v,hv⟩ := h.2.1
  have hh := h.1 hv
  rw [←he] at hh
  exact (mem_sdiff.mp (mem_erase.mp hh).2).2 hv
lemma goodcut_disjoint {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) :
    Disjoint B ((G.vertices\B).erase r) := disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (mem_erase.mp hy).2).2 hx
lemma goodcut_union {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) :
    B∪((G.vertices\B).erase r)=G.vertices.erase r := by
  ext v
  simp only [mem_union,mem_erase,mem_sdiff]
  constructor
  · intro hv; rcases hv with hv|hv
    · exact mem_erase.mp (h.1 hv)
    · tauto
  · intro hv; by_cases h : v∈B <;> tauto
lemma goodcut_perm {G : MultiGraph} {r : ℕ} {B : Finset ℕ} (h : GoodCut G r B) :
    (G.vertices.erase r).toList.Perm (B.toList++((G.vertices\B).erase r).toList) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) _).mpr
  · intro v; simp [←goodcut_union h]
  · apply List.nodup_append.mpr
    refine ⟨nodup_toList _,nodup_toList _,?_⟩
    intro x hx y hy heq
    subst y
    exact disjoint_left.mp (goodcut_disjoint h) (mem_toList.mp hx) (mem_toList.mp hy)

/-- The anchored graph inequality, strengthened to arbitrary unit-ball
    vectors independently at all incidences of the root. -/
theorem anchored_bound (prior : SpanningInput) (G : MultiGraph) (r : ℕ) (hr : r∈G.vertices)
    (hc : G.Connected) (he : G.EvenCut) (K : ℕ→Bilin H) (b : ℕ→Bool→H) (hb : ∀ e s,‖b e s‖≤1) (a : ℕ→S) :
    |eval F G K r b (G.vertices.erase r).toList a|≤1 := by
  generalize hn : (G.vertices.erase r).card=n
  induction n using Nat.strong_induction_on generalizing G K b a with
  | h n ih =>
    rcases tree_or_cut prior G r hr hc he with hT|⟨B,hB⟩
    · obtain ⟨l₁,l₂,T,U,h1,h2,hD,hp,hq⟩ := hT
      exact two_trees_bound F G K r b hb h1 h2 hD hp.symm hq.symm a
    · obtain ⟨e,f,hne,hEF⟩ := card_eq_two.mp hB.2.2.2
      have he' : e∈G.cut B := by simp [hEF]
      have hf' : f∈G.cut B := by simp [hEF]
      have hrB := goodcut_not_root hB
      have hBsub := goodcut_sub hB
      have hi : (insideG G B r).Connected := inside_connected G B hr hrB hBsub hc
      have hei : (insideG G B r).EvenCut := inside_even G B hBsub he
      have hri : r∈(insideG G B r).vertices := by change r∈insert r B; simp
      have hil : (insideG G B r).vertices.erase r=B := by change (insert r B).erase r=B; simp [hrB]
      have hic : B.card<n := by rw [←hn]; exact goodcut_card hB
      have hkernel (p q : H) (hp : ‖p‖≤1) (hq : ‖q‖≤1) : |kernelMap F G K B e f a p q|≤1 := by
        have H := ih B.card hic (insideG G B r) hri hi hei K (inAnchor e f p q) (inAnchor_bound e f hp hq) a (by rw [hil])
        unfold eval at H
        rw [hil, inside_prod_eq F G K B hrB hEF hne] at H
        exact H
      let M : Bilin H := ⟨kernelMap F G K B e f a,bound_from_ball _ hkernel⟩
      let Go := outsideG G B he' hf'
      have hro : r∈Go.vertices := mem_sdiff.mpr ⟨hr,hrB⟩
      have hco : Go.Connected := outside_connected G B he' hf' hEF hne hBsub hc
      have heo : Go.EvenCut := outside_even G B he' hf' hEF hne hBsub he
      have hoc : (Go.vertices.erase r).card<n := by
        rw [←hn]
        exact card_lt_card (goodcut_out_sub hB)
      have hout := ih (Go.vertices.erase r).card hoc Go hro hco heo (outK K e M) (outAnchor G B b e f) (outAnchor_bound G B b e f hb) a rfl
      unfold eval at *
      have hp := goodcut_perm hB
      change (G.vertices.erase r).toList.Perm (B.toList++(Go.vertices.erase r).toList) at hp
      rw [int_perm F.w hp,integrate_append,contract_eval F G K B r b he' hf' hEF hne hrB a M rfl]
      exact hout

/-- Unanchored graph product. -/
def baseProd (G : MultiGraph) (K : ℕ→Bilin H) : Fun S ℕ := fun a=>∏ e∈G.edges,(K e).map (F.u (a (G.src e))) (F.u (a (G.dst e)))
lemma baseProd_eq (G : MultiGraph) (K : ℕ→Bilin H) (r : ℕ) (a : ℕ→S) :
    baseProd F G K a=prod F G K r (fun _ _=>F.u (a r)) G.edges a := by
  unfold baseProd prod
  apply prod_congr rfl; intro e he
  have h (v z : ℕ) (s : Bool) : pt F r (fun _ _=>F.u (a r)) v z s a=F.u (a v) := by unfold pt; split <;> simp_all
  simp [ef,h]

theorem connected_bound (prior : SpanningInput) (G : MultiGraph) (K : ℕ→Bilin H)
    (hn : G.vertices.Nonempty) (hc : G.Connected) (he : G.EvenCut) (a : ℕ→S) :
    |integrate F.w G.vertices.toList (baseProd F G K) a|≤F.mass := by
  obtain ⟨r,hr⟩ := hn
  let l := (G.vertices.erase r).toList
  have hp : G.vertices.toList.Perm (l++[r]) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) _).mpr
    · intro v; simp [l]; by_cases h : v=r <;> simp_all
    · apply List.nodup_append.mpr
      refine ⟨nodup_toList _,by simp,?_⟩
      intro x hx y hy; simp only [List.mem_singleton] at hy; subst y
      exact (mem_erase.mp (mem_toList.mp hx)).1
  have heq : baseProd F G K = fun a=>prod F G K r (fun _ _=>F.u (a r)) G.edges a := funext (baseProd_eq F G K r)
  rw [int_perm F.w hp,integrate_append,heq]
  have hP := int_param F.w l (fun a : ℕ→S=>F.u (a r)) (fun p=>prod F G K r (fun _ _=>p) G.edges)
    (fun v hv a s=>by have hne : r≠v := (mem_erase.mp (mem_toList.mp hv)).1.symm; rw [Function.update_of_ne hne])
  have hP' : integrate F.w l (fun a=>prod F G K r (fun _ _=>F.u (a r)) G.edges a) = fun a=>integrate F.w l (prod F G K r (fun _ _=>F.u (a r)) G.edges) a := hP
  rw [hP']
  have hbound (a : ℕ→S) : |integrate F.w l (prod F G K r (fun _ _=>F.u (a r)) G.edges) a|≤1 :=
    anchored_bound F prior G r hr hc he K _ (fun _ _=>(F.unit _).le) a
  change |avg F.w r (fun a=>integrate F.w l (prod F G K r (fun _ _=>F.u (a r)) G.edges) a) a|≤F.mass
  unfold avg
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [←F.total]
  apply sum_le_sum; intro s hs
  rw [abs_mul,abs_of_nonneg (F.nonneg s)]
  exact mul_le_of_le_one_right (F.nonneg s) (hbound _)

end
end MS
