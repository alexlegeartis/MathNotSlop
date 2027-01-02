import Base
open Set
namespace NP
theorem unique_contact {K : Set V} (hc : IsCompact K) (hs : StrictConvex ℝ K)
    (hz : (0 : V) ∈ frontier K) {s : ℝ} (ht : 1 < s) :
    K ⊆ (fun x : V => s • x) '' K ∧
    frontier K ∩ frontier ((fun x : V => s • x) '' K) = {0} := by
  have hp : 0 < s := lt_trans zero_lt_one ht
  have hi : 0 < s⁻¹ := inv_pos.mpr hp
  have hj : 0 < 1 - s⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have h0 : (0 : V) ∈ K := hc.isClosed.closure_eq ▸ (show (0 : V) ∈ closure K from hz.1)
  let L := (fun x : V => s • x) '' K
  have mem (x : V) (h : s⁻¹ • x ∈ K) : x ∈ L :=
    ⟨_, h, smul_inv_smul₀ hp.ne' x⟩
  have sub : K ⊆ L := by
    intro x hx
    apply mem
    simpa only [smul_zero, add_zero] using hs.convex hx h0 hi.le hj.le (by ring)
  refine ⟨sub, ?_⟩
  change frontier K ∩ frontier L = {0}
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    change x = 0
    by_contra h
    have hk : x ∈ K := by simpa only [hc.isClosed.closure_eq] using
      (show x ∈ closure K from hx.1)
    have hm : s⁻¹ • x ∈ interior K := by
      simpa only [smul_zero, add_zero] using hs hk h0 h hi hj (by ring)
    apply hl.2
    exact interior_maximal (show (fun z : V => s⁻¹ • z) ⁻¹' interior K ⊆ L from
      fun z hz' => mem z (interior_subset hz'))
      (isOpen_interior.preimage (show Continuous (fun z : V => s⁻¹ • z) by fun_prop)) hm
  · intro hzero
    change x = 0 at hzero
    subst x
    refine ⟨hz, subset_closure (sub h0), ?_⟩
    intro hl
    apply hz.2
    have pre : (fun z : V => s • z) ⁻¹' interior L ⊆ K := by
      intro z h
      obtain ⟨y, hy, he⟩ := (show s • z ∈ L from interior_subset h)
      have eq := congrArg (fun w : V => s⁻¹ • w) he
      simp only [inv_smul_smul₀ hp.ne'] at eq
      exact eq ▸ hy
    exact interior_maximal pre (isOpen_interior.preimage (show Continuous (fun z : V => s • z) by fun_prop))
      (show s • (0 : V) ∈ interior L by simpa using hl)
end NP
