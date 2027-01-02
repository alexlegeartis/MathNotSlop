import TopologyBase
namespace Langi.Data
open Set Filter Topology
noncomputable section
variable (D : Data)
lemma normal_exists (d : V) : ∃ x : V, D.F x ≤ 1 ∧
    ∀ y, D.F y ≤ 1 → dot (perp d) y ≤ dot (perp d) x := by
  obtain ⟨x,hx,hm⟩ := D.compact.exists_isMaxOn ⟨0,by simp [D.zero]⟩
    (show Continuous (fun x => dot (perp d) x) by unfold dot; fun_prop).continuousOn
  exact ⟨x,hx,fun y hy => hm hy⟩
def normal (d : V) := Classical.choose (D.normal_exists d)
lemma n_spec (d : V) : D.F (D.normal d) ≤ 1 ∧
    ∀ y, D.F y ≤ 1 → dot (perp d) y ≤ dot (perp d) (D.normal d) :=
  Classical.choose_spec (D.normal_exists d)
lemma npos {d : V} (hd : d ≠ 0) : 0 < dot (perp d) (D.normal d) := by
  have p := perp_ne hd
  apply lt_of_lt_of_le _ ((D.n_spec d).2 _ (D.normalized p).le)
  rw [dot_smul]
  exact mul_pos (inv_pos.mpr (D.pos _ p)) (dot_self_pos p)
lemma normal_trans {d : V} (hd : d ≠ 0) : 0 < det d (D.normal d) := by
  have h := D.npos hd
  unfold perp dot at h
  dsimp at h
  unfold det
  linarith
lemma nbound (d y : V) : dot (perp d) y ≤ D.F y * dot (perp d) (D.normal d) := by
  by_cases h : y = 0
  · simp [h,D.zero]
  have t := (D.n_spec d).2 _ (D.normalized h).le
  rw [dot_smul,inv_mul_le_iff₀ (D.pos y h)] at t
  exact t
lemma normal_unit {d : V} (hd : d ≠ 0) : D.F (D.normal d) = 1 := by
  refine le_antisymm (D.n_spec d).1 ?_
  apply le_of_mul_le_mul_right _ (D.npos hd)
  rw [one_mul]
  exact D.nbound d _
lemma normal_orth {d : V} (hd : d ≠ 0) : dot (D.g (D.normal d)) d = 0 := by
  have p := D.npos hd
  let z := (dot (perp d) (D.normal d))⁻¹ • perp d
  have e : z = D.g (D.normal d) := by
    apply D.g_unique (D.unit_ne (D.normal_unit hd))
    · unfold z
      rw [smul_dot, inv_mul_cancel₀ p.ne',D.normal_unit hd]
    · intro y
      unfold z
      rw [smul_dot, inv_mul_le_iff₀ p,mul_comm]
      exact D.nbound d y
  rw [←e]
  unfold z
  rw [smul_dot,show dot (perp d) d = 0 by simp [perp,dot]; ring,mul_zero]
lemma unique_normal {d : V} (hd : d ≠ 0) {y : V} (hy : D.F y ≤ 1)
    (he : dot (perp d) (D.normal d) ≤ dot (perp d) y) : y = D.normal d := by
  have p := D.npos hd
  have e : D.F y = 1 := by
    refine le_antisymm hy (le_of_mul_le_mul_right ?_ p)
    rw [one_mul]
    exact he.trans (D.nbound d y)
  by_contra ne
  have h := D.strict y _ e (D.normal_unit hd) ne
  have t := D.nbound d ((1/2:ℝ) • (y+D.normal d))
  rw [dot_smul,dot_add] at t
  linarith [mul_lt_mul_of_pos_right h p]
lemma normal_cont : ContinuousOn D.normal ({0}ᶜ : Set V) := by
  intro d hd
  have hn : d ≠ 0 := hd
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_def]
  intro s hs
  obtain ⟨o,hos,ho,hdo⟩ := mem_nhds_iff.mp hs
  let K := {y | D.F y ≤ 1} \ o
  have hk : IsCompact K := D.compact.diff ho
  let A : Set (V × V) := {p | dot (perp p.1) p.2 < dot (perp p.1) (D.normal d)}
  have op : IsOpen A := by
    unfold A
    apply isOpen_lt <;> unfold dot perp <;> fun_prop
  have sub : ({d}:Set V) ×ˢ K ⊆ A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x=d at hx
    subst x
    exact lt_of_not_ge fun h => hy.2 (by rw [D.unique_normal hn hy.1 h]; exact hdo)
  obtain ⟨u,v,hu,_,du,kv,uv⟩ := generalized_tube_lemma isCompact_singleton hk op sub
  refine mem_of_superset (hu.mem_nhds (du (mem_singleton d))) ?_
  intro x hx
  apply hos
  by_contra hh
  have hkx : D.normal x ∈ K := ⟨(D.n_spec x).1,hh⟩
  have f : dot (perp x) (D.normal x) < dot (perp x) (D.normal d) :=
    uv (show (x,D.normal x) ∈ u ×ˢ v from ⟨hx,kv hkx⟩)
  exact (not_lt_of_ge ((D.n_spec x).2 _ (D.n_spec d).1)) f
end
end Langi.Data
