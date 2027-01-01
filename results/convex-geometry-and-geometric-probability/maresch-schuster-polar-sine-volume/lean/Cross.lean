import Component
open scoped BigOperators
namespace MS
noncomputable section
open Finset

variable {A : Type} [Fintype A] [DecidableEq A]
private lemma prod_indicator {ι : Type} (T : Finset ι) (p : ι→Prop) [DecidablePred p] :
    (∏ i∈T,(if p i then (1:ℝ) else 0))=if ∀ i∈T,p i then 1 else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => rw [prod_insert hx,ih]; simp only [mem_insert,forall_eq_or_imp]; split <;> split <;> simp_all

def colorProd (r : ℕ) (l : List ℕ) : Fun A ℕ := fun a=>(l.map fun v=>if a v=a r then (1:ℝ) else 0).prod
lemma colorProd_if (r : ℕ) (l : List ℕ) (a : ℕ→A) : colorProd r l a=if ∀ v∈l,a v=a r then 1 else 0 := by
  induction l with
  | nil => simp [colorProd]
  | cons v l ih =>
    change (if a v=a r then (1:ℝ) else 0)*colorProd r l a = _
    rw [ih]; simp only [List.mem_cons,forall_eq_or_imp]; split <;> split <;> simp_all
lemma colorProd_indep {r v : ℕ} {l : List ℕ} (hvr : v≠r) (hv : v∉l) : Indep v (colorProd (A:=A) r l) := by
  intro a s
  rw [colorProd_if,colorProd_if]
  have he : (∀ x∈l,Function.update a v s x=Function.update a v s r) ↔ ∀ x∈l,a x=a r := by
    refine forall_congr' fun x=>imp_congr_right fun hx=>?_ 
    rw [Function.update_of_ne (show x≠v from fun h=>hv (h ▸ hx)),Function.update_of_ne hvr.symm]
  simp only [he]
lemma avg_color_cons {w : A→ℝ} (hw : ∀ s,w s=1) {r v : ℕ} {l : List ℕ} (hvr : v≠r) (hv : v∉l) :
    avg w v (colorProd r (v::l))=colorProd r l := by
  have he : colorProd (A:=A) r (v::l)=(fun a=>if a v=a r then (1:ℝ) else 0)*colorProd r l := rfl
  rw [he,avg_mul_indep w v _ _ (colorProd_indep hvr hv)]
  funext a
  have h : avg w v (fun a=>if a v=a r then (1:ℝ) else 0) a=1 := by
    unfold avg
    simp [Function.update_of_ne hvr.symm,hw]
  change avg w v _ a * colorProd r l a = _
  rw [h,one_mul]
lemma int_color {w : A→ℝ} (hw : ∀ s,w s=1) {r : ℕ} {l : List ℕ} (h : l.Nodup) (hr : r∉l) :
    integrate w l (colorProd r l)=fun _=>1 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp h
    have hvr : v≠r := fun h=>hr (by simp [h])
    simp only [integrate,avg_color_cons hw hvr hv]
    exact ih hl (fun hr' =>hr (by simp [hr']))

lemma color_constant (G : MultiGraph) (hc : G.Connected) {r : ℕ} (hr : r∈G.vertices) (a : ℕ→A) :
    (∀ e∈G.edges,a (G.src e)=a (G.dst e)) ↔ ∀ v∈G.vertices.erase r,a v=a r := by
  constructor
  · intro h v hv
    let B := G.vertices.filter fun z=>a z=a r
    have hrB : r∈B := by simp [B,hr]
    have hB : B⊆G.vertices := filter_subset ..
    have he : B=G.vertices := by
      by_contra hn
      obtain ⟨e,he⟩ := hc B hB ⟨r,hrB⟩ hn
      obtain ⟨hE,hcut⟩ := mem_filter.mp he
      have hs := G.mem_src e hE; have hd := G.mem_dst e hE
      simp [B,hs,hd,h e hE] at hcut
    have hvB : v∈B := he ▸ (mem_erase.mp hv).2
    exact (mem_filter.mp hvB).2
  · intro h e he
    have hh (v : ℕ) (hv : v∈G.vertices) : a v=a r := by
      by_cases hvr : v=r
      · simp [hvr]
      · exact h v (mem_erase.mpr ⟨hvr,hv⟩)
    exact (hh _ (G.mem_src e he)).trans (hh _ (G.mem_dst e he)).symm

variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H) (C : Frame A H) (K : ℕ→Bilin H)
lemma cross_prod_eq (hd : ∀ e s t,(K e).map (C.u s) (C.u t)=if s=t then 1 else 0)
    (G : MultiGraph) (hc : G.Connected) {r : ℕ} (hr : r∈G.vertices) :
    baseProd C G K=colorProd r (G.vertices.erase r).toList := by
  funext a
  unfold baseProd
  simp only [hd]
  rw [prod_indicator,colorProd_if]
  have he := color_constant G hc hr a
  simp only [mem_toList]
  simp only [he]

theorem cross_connected (hw : ∀ s,C.w s=1) (hd : ∀ e s t,(K e).map (C.u s) (C.u t)=if s=t then 1 else 0)
    (G : MultiGraph) (hn : G.vertices.Nonempty) (hc : G.Connected) (a : ℕ→A) :
    integrate C.w G.vertices.toList (baseProd C G K) a=C.mass := by
  obtain ⟨r,hr⟩ := hn
  let l := (G.vertices.erase r).toList
  have hp : G.vertices.toList.Perm (l++[r]) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) _).mpr
    · intro v; simp [l]; by_cases h : v=r <;> simp_all
    · apply List.nodup_append.mpr
      refine ⟨nodup_toList _,by simp,?_⟩
      intro x hx y hy; simp only [List.mem_singleton] at hy; subst y
      exact (mem_erase.mp (mem_toList.mp hx)).1
  rw [int_perm C.w hp,integrate_append,cross_prod_eq C K hd G hc hr,int_color hw (nodup_toList _) (by simp),integrate,integrate,avg_const]
  simp [C.total]

/-- All Eulerian graphs, including disconnected and empty ones: their
    integrated signed products are bounded in absolute value by the
    corresponding integrals in the orthogonal cross model. -/
theorem graph_compare (prior : SpanningInput) (hm : F.mass=C.mass) (hw : ∀ s,C.w s=1)
    (hd : ∀ e s t,(K e).map (C.u s) (C.u t)=if s=t then 1 else 0)
    (G : MultiGraph) (he : G.EvenCut) (a : ℕ→S) (c : ℕ→A) :
    |integrate F.w G.vertices.toList (baseProd F G K) a| ≤ integrate C.w G.vertices.toList (baseProd C G K) c := by
  generalize hn : G.vertices.card=n
  induction n using Nat.strong_induction_on generalizing G a c with
  | h n ih =>
    by_cases hV : G.vertices.Nonempty
    · by_cases hc : G.Connected
      · rw [cross_connected C K hw hd G hV hc c,←hm]
        exact connected_bound F prior G K hV hc he a
      · unfold MultiGraph.Connected at hc
        push_neg at hc
        obtain ⟨B,hB,hne,hneq,hcut⟩ := hc
        have hcut' : G.cut B=∅ := hcut
        have h1 : B.card<n := by rw [←hn]; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB,hneq⟩)
        have h2 : (G.vertices\B).card<n := by
          rw [←hn]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h=>by obtain ⟨x,hx⟩ := hne; exact (mem_sdiff.mp (h ▸ hB hx)).2 hx⟩)
        have hc' : G.cut (G.vertices\B)=∅ := by rw [G.cut_compl hB,hcut']
        have H1 := ih B.card h1 (restrictG G B) (restrict_even hcut' hB he) a c rfl
        have H2 := ih (G.vertices\B).card h2 (restrictG G (G.vertices\B)) (restrict_even hc' sdiff_subset he) a c rfl
        rw [disconnected_factor F K G hB hcut',disconnected_factor C K G hB hcut',abs_mul]
        exact mul_le_mul H1 H2 (abs_nonneg _) ((abs_nonneg _).trans H1)
    · have hV' := not_nonempty_iff_eq_empty.mp hV
      have hE : G.edges=∅ := by
        by_contra h; obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h
        have h := G.mem_src e he; rw [hV'] at h; exact notMem_empty _ h
      simp [hV',hE,integrate,baseProd]

end
end MS
