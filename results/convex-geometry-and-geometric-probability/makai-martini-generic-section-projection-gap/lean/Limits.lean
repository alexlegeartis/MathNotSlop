import Geo
open scoped Topology BigOperators
open Set Metric Filter TopologicalSpace
namespace MM
noncomputable section
lemma nearest {d} (K L : HC d) (x : V d) (hx : x ∈ (K : Set (V d))) :
    ∃ y ∈ (L : Set (V d)), dist x y ≤ dist K L := by
  obtain ⟨y,hy,hd⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  refine ⟨y,hy,?_⟩
  rw [← hd,NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem hx (edist_ne_top K L)
lemma approx {d} {K : HC d} {Kn : ℕ → HC d} (hK : Tendsto Kn atTop (𝓝 K))
    {x : V d} (hx : x ∈ (K : Set (V d))) :
    ∃ xn : ℕ → V d, (∀ n, xn n ∈ (Kn n : Set (V d))) ∧ Tendsto xn atTop (𝓝 x) := by
  choose xn hxn hdist using fun n => nearest K (Kn n) x hx
  refine ⟨xn,hxn, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg)
  · intro n
    simpa [dist_comm] using hdist n
  · simpa only [dist_comm] using (tendsto_iff_dist_tendsto_zero.mp hK)
lemma mem_limit {d} {K : HC d} {Kn : ℕ → HC d} {x : V d} {xn : ℕ → V d}
    (hK : Tendsto Kn atTop (𝓝 K)) (hx : Tendsto xn atTop (𝓝 x))
    (hm : ∀ n, xn n ∈ (Kn n : Set (V d))) : x ∈ (K : Set (V d)) := by
  have ht := uniformContinuous_infDist_Hausdorff_dist.continuous.continuousAt.tendsto.comp
    (hx.prodMk_nhds hK)
  have he : (fun n => infDist (xn n) (Kn n : Set (V d))) = fun _ => 0 := by
    funext n; exact infDist_zero_of_mem (hm n)
  change Tendsto (fun n => infDist (xn n) (Kn n : Set (V d))) atTop (𝓝 (infDist x (K : Set (V d)))) at ht
  rw [he] at ht
  exact K.isCompact.isClosed.mem_iff_infDist_zero K.nonempty |>.mpr
    (tendsto_nhds_unique ht tendsto_const_nhds)
lemma common_compact {d} {K : HC d} {Kn : ℕ → HC d} (hK : Tendsto Kn atTop (𝓝 K)) :
    ∃ C : Set (V d), IsCompact C ∧ ∀ n, (Kn n : Set (V d)) ⊆ C := by
  let C := ⋃ L ∈ insert K (range Kn), (L : Set (V d))
  refine ⟨C,NonemptyCompacts.isCompact_biUnion_coe_of_isCompact hK.isCompact_insert_range,?_⟩
  intro n x hx
  exact mem_iUnion.mpr ⟨Kn n,mem_iUnion.mpr ⟨mem_insert_of_mem _ (mem_range_self n),hx⟩⟩
lemma projC_dist_le {d k} (K : HC d) (f g : Fin k → V d) {R : ℝ}
    (hR : 0 ≤ R) (hbound : ∀ x ∈ (K : Set (V d)), ‖x‖ ≤ R) :
    dist (projC f K) (projC g K) ≤ d*‖f-g‖*R := by
  rw [NonemptyCompacts.dist_eq]
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨project g x,⟨x,hx,rfl⟩,?_⟩
    rw [dist_eq_norm]
    exact (norm_proj_sub f g x).trans (by gcongr; exact hbound x hx)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨project f x,⟨x,hx,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact (norm_proj_sub f g x).trans (by gcongr; exact hbound x hx)
lemma tend_projC_fixed {d k} (K : HC d) {fn : ℕ → Fin k → V d} {f : Fin k → V d}
    (hf : Tendsto fn atTop (𝓝 f)) :
    Tendsto (fun n => projC (fn n) K) atTop (𝓝 (projC f K)) := by
  obtain ⟨R,hR0⟩ := K.isCompact.isBounded.subset_closedBall (0 : V d)
  have hR : 0 ≤ max R 0 := le_max_right _ _
  have hb : ∀ x ∈ (K : Set (V d)), ‖x‖ ≤ max R 0 := by
    intro x hx
    have hh := hR0 hx
    have h' : ‖x‖ ≤ R := by simpa [dist_eq_norm] using hh
    exact h'.trans (le_max_left _ _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => projC_dist_le K (fn n) f hR hb)
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp hf
  simpa using (ht.const_mul (d:ℝ)).mul_const (max R 0)
lemma tend_project {d k} {xn : ℕ → V d} {x : V d} {fn : ℕ → Fin k → V d} {f : Fin k → V d}
    (hx : Tendsto xn atTop (𝓝 x)) (hf : Tendsto fn atTop (𝓝 f)) :
    Tendsto (fun n => project (fn n) (xn n)) atTop (𝓝 (project f x)) :=
  continuous_project.continuousAt.tendsto.comp (hf.prodMk_nhds hx)
lemma tend_dot {d} {xn yn : ℕ → V d} {x y : V d}
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y)) :
    Tendsto (fun n => dot (xn n) (yn n)) atTop (𝓝 (dot x y)) :=
  continuous_dot.continuousAt.tendsto.comp (hx.prodMk_nhds hy)
lemma convex_limit {d} {Kn : ℕ → HC d} {K : HC d}
    (hK : Tendsto Kn atTop (𝓝 K)) (hc : ∀ n, Convex ℝ (Kn n : Set (V d))) :
    Convex ℝ (K : Set (V d)) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨xn,hxn,hxlim⟩ := approx hK hx
  obtain ⟨yn,hyn,hylim⟩ := approx hK hy
  exact mem_limit hK ((tendsto_const_nhds.smul hxlim).add (tendsto_const_nhds.smul hylim))
    (fun n => hc n (hxn n) (hyn n) ha hb hab)
abbrev PFrame (d k : ℕ) := (Fin k → V d) × V d × ℝ
def normalOffsets {d} (C : Set (V d)) : Set ℝ :=
  (fun p : V d × V d => dot p.1 p.2) '' ({u : V d | unit u} ×ˢ C)
lemma compact_params {d k} {C : Set (V d)} (hC : IsCompact C) :
    IsCompact ({f : Fin k → V d | onFrame f} ×ˢ ({u : V d | unit u} ×ˢ normalOffsets C)) :=
  compact_frame.prod (compact_unit.prod ((compact_unit.prod hC).image continuous_dot))
lemma params_subseq {d k} {C : Set (V d)} (hC : IsCompact C)
    (fn : ℕ → Fin k → V d) (ηn : ℕ → V d) (bn : ℕ → ℝ)
    (hf : ∀ n, onFrame (fn n)) (hη : ∀ n, unit (ηn n))
    (hb : ∀ n, ∃ y ∈ C, dot (ηn n) y = bn n) :
    ∃ (f : Fin k → V d) (η : V d) (b : ℝ) (ψ : ℕ → ℕ),
      onFrame f ∧ unit η ∧ StrictMono ψ ∧
      Tendsto (fn ∘ ψ) atTop (𝓝 f) ∧ Tendsto (ηn ∘ ψ) atTop (𝓝 η) ∧
      Tendsto (bn ∘ ψ) atTop (𝓝 b) := by
  let pn : ℕ → PFrame d k := fun n => (fn n,ηn n,bn n)
  have hp : ∀ n, pn n ∈ ({f : Fin k → V d | onFrame f} ×ˢ
      ({u : V d | unit u} ×ˢ normalOffsets C)) := by
    intro n
    obtain ⟨y,hy,hb'⟩ := hb n
    exact ⟨hf n,hη n,⟨(ηn n,y),⟨hη n,hy⟩,hb'⟩⟩
  obtain ⟨p,hp',ψ,hψ,hlim⟩ := (compact_params (k:=k) hC).tendsto_subseq hp
  change Tendsto (fun n => (fn (ψ n),ηn (ψ n),bn (ψ n))) atTop (𝓝 p) at hlim
  have h₁ : Tendsto (fun n => fn (ψ n)) atTop (𝓝 p.1) := hlim.fst_nhds
  have h₂ : Tendsto (fun n => (ηn (ψ n),bn (ψ n))) atTop (𝓝 p.2) := hlim.snd_nhds
  have h₃ : Tendsto (fun n => ηn (ψ n)) atTop (𝓝 p.2.1) := h₂.fst_nhds
  have h₄ : Tendsto (fun n => bn (ψ n)) atTop (𝓝 p.2.2) := h₂.snd_nhds
  exact ⟨p.1,p.2.1,p.2.2,ψ,hp'.1,hp'.2.1,hψ,h₁,h₃,h₄⟩
end
end MM
