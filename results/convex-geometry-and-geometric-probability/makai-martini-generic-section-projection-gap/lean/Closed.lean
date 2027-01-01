import Limits
open scoped Topology BigOperators
open Set Metric Filter TopologicalSpace
namespace MM
noncomputable section
lemma proj_cut_limit {d k} {Kn : ℕ → HC d} {K : HC d}
    {fn : ℕ → Fin k → V d} {f : Fin k → V d}
    {ηn : ℕ → V d} {η : V d} {bn : ℕ → ℝ} {b : ℝ}
    {zn : ℕ → V k} {z : V k}
    (hK : Tendsto Kn atTop (𝓝 K)) (hf : Tendsto fn atTop (𝓝 f))
    (hη : Tendsto ηn atTop (𝓝 η)) (hb : Tendsto bn atTop (𝓝 b))
    (hz : Tendsto zn atTop (𝓝 z))
    (hmem : ∀ n, zn n ∈ project (fn n) '' cut (Kn n : Set (V d)) (ηn n) (bn n)) :
    z ∈ project f '' cut (K : Set (V d)) η b := by
  choose yn hyn hyz using hmem
  obtain ⟨C,hC,hsub⟩ := common_compact hK
  obtain ⟨y,hy,ψ,hψ,hylim⟩ := hC.tendsto_subseq (fun n => hsub n (hyn n).1)
  have hψ' := hψ.tendsto_atTop
  have hyK := mem_limit (hK.comp hψ') hylim (fun n => (hyn (ψ n)).1)
  have hcut : dot η y = b := by
    have ht := tend_dot (hη.comp hψ') hylim
    have he : (fun n => dot (ηn (ψ n)) (yn (ψ n))) = bn ∘ ψ := by
      funext n; exact (hyn (ψ n)).2
    change Tendsto (fun n => dot (ηn (ψ n)) (yn (ψ n))) atTop (𝓝 (dot η y)) at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht (hb.comp hψ')
  have hproj : project f y = z := by
    have ht := tend_project hylim (hf.comp hψ')
    have he : (fun n => project (fn (ψ n)) (yn (ψ n))) = zn ∘ ψ := by
      funext n; exact hyz (ψ n)
    change Tendsto (fun n => project (fn (ψ n)) (yn (ψ n))) atTop (𝓝 (project f y)) at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht (hz.comp hψ')
  exact ⟨y,⟨hyK,hcut⟩,hproj⟩
lemma eq_lifts {d k} {K : HC d} {f : Fin k → V d} {η : V d} {b : ℝ}
    (he : Equality (K : Set (V d)) f η b) (z : V d) (hz : z ∈ (K : Set (V d))) :
    ∃ y ∈ cut (K : Set (V d)) η b, project f y = project f z := by
  have hh : project f z ∈ project f '' (K : Set (V d)) := ⟨z,hz,rfl⟩
  rw [← he] at hh
  exact hh
lemma bad_seq_closed {d k} {Kn : ℕ → HC d} {K : HC d}
    (hK : Tendsto Kn atTop (𝓝 K)) (hb : ∀ n, Bad (k:=k) (Kn n : Set (V d))) :
    Bad (k:=k) (K : Set (V d)) := by
  choose fn ηn bn hf hη he using hb
  obtain ⟨C,hC,hsub⟩ := common_compact hK
  have hoff : ∀ n, ∃ y ∈ C, dot (ηn n) y = bn n := by
    intro n
    obtain ⟨z,hz⟩ := (Kn n).nonempty
    obtain ⟨y,hy,_⟩ := eq_lifts (he n) z hz
    exact ⟨y,hsub n hy.1,hy.2⟩
  obtain ⟨f,η,b,ψ,hframe,hunit,hψ,hflim,hηlim,hblim⟩ :=
    params_subseq hC fn ηn bn hf hη hoff
  refine ⟨f,η,b,hframe,hunit,?_⟩
  apply Subset.antisymm
  · exact Set.image_mono (fun _ hx => hx.1)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨xn,hxn,hxlim⟩ := approx (hK.comp hψ.tendsto_atTop) hx
  apply proj_cut_limit (hK.comp hψ.tendsto_atTop) hflim hηlim hblim
    (tend_project hxlim hflim)
  intro n
  exact eq_lifts (he (ψ n)) (xn n) (hxn n)
lemma closed_bad {d k : ℕ} : IsClosed {K : HC d | Bad (k:=k) (K : Set (V d))} := by
  apply isSeqClosed_iff_isClosed.mp
  intro Kn K hb hK
  exact bad_seq_closed hK hb
lemma bad_to_two {d k : ℕ} {K : HC d} (hk : 2 ≤ k) :
    Bad (k:=k) (K : Set (V d)) → Bad (k:=2) (K : Set (V d)) := by
  rintro ⟨f,η,b,hf,hη,he⟩
  let idx : Fin 2 → Fin k := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hi : Function.Injective idx := fun i j h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
  let f₂ := f ∘ idx
  refine ⟨f₂,η,b,?_,hη,?_⟩
  · intro i j
    change dot (f (idx i)) (f (idx j)) = _
    rw [hf]
    simp [hi.eq_iff]
  apply Subset.antisymm
  · exact Set.image_mono (fun _ hx => hx.1)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := eq_lifts he x hx
    refine ⟨y,hy,?_⟩
    funext j
    exact congrFun hxy (idx j)
def Good {d} (K : HC d) : Prop := ¬ Bad (k:=2) (K : Set (V d))
lemma good_no_bad {d k} {K : HC d} (hK : Good K) (hk : 2 ≤ k) :
    ¬ Bad (k:=k) (K : Set (V d)) :=
  fun hb => hK (bad_to_two hk hb)
lemma open_good {d} : IsOpen {K : HC d | Good K} :=
  (closed_bad (d:=d) (k:=2)).isOpen_compl
lemma good_near {d} {K : HC d} (hK : Good K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : HC d, dist L K < ε → Good L := by
  exact Metric.isOpen_iff.mp open_good K hK
end
end MM
