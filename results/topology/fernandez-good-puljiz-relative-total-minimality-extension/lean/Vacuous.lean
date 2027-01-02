import Base
import Mathlib.Tactic
open Set Topology TopologicalSpace Filter
namespace FGP
abbrev Bits264 := ℕ → Bool
variable {K : Type*} [TopologicalSpace K]
def addZero (s : Bits264) : Bits264
  | 0 => false
  | n+1 => s n
def zeroEmb (x : K) : K × Bits264 := (x,fun _ => false)
def pad (f : K → K) (p : K × Bits264) := (f p.1, addZero p.2)
lemma zero_mem (p : K × Bits264) : p ∈ range (@zeroEmb K) ↔ ∀ n, p.2 n = false := by
  constructor
  · rintro ⟨x,rfl⟩ n; rfl
  · intro h; exact ⟨p.1,Prod.ext rfl (funext fun n => (h n).symm)⟩
lemma pad_no_ext (f : K → K) (u : ℤ → K × Bits264) (hu : FullOrbit (pad f) u) :
    u 0 ∈ range (@zeroEmb K) := by
  have H : ∀ n : ℕ, ∀ j : ℤ, (u j).2 n = false := by
    intro n
    induction n with
    | zero =>
      intro j
      have e := hu (j-1)
      rw [sub_add_cancel] at e
      rw [← e]; rfl
    | succ n ih =>
      intro j
      have e := hu (j-1)
      rw [sub_add_cancel] at e
      rw [← e]; exact ih (j-1)
  exact (zero_mem _).2 fun n => H n 0
def flipAt (p : K × Bits264) (n : ℕ) : K × Bits264 :=
  (p.1,fun j => if n = j then !(p.2 j) else p.2 j)
lemma flip_tends (p : K × Bits264) : Tendsto (flipAt p) atTop (𝓝 p) := by
  change Tendsto (fun n : ℕ => (p.1, (flipAt p n).2)) atTop (𝓝 (p.1,p.2))
  refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  simp [flipAt,ne_of_gt hn]
lemma flip_ne (p : K × Bits264) (n : ℕ) : flipAt p n ≠ p := by
  intro e
  have h := congrArg (fun q : K × Bits264 => q.2 n) e
  simp only [flipAt, if_true] at h
  cases he : p.2 n <;> simp [he] at h
lemma pad_perfect (K : Type*) [TopologicalSpace K] : PerfectSpace (K × Bits264) := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro p
  have h : Tendsto (flipAt p) atTop (𝓝[≠] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨flip_tends p,Eventually.of_forall (flip_ne p)⟩
  exact h.neBot
theorem pad_extended [Nonempty K] [CompactSpace K] [T2Space K] {f : K → K}
    (hf : Continuous f) : Extended f (pad f) zeroEmb := by
  have hi : IsEmbedding (@zeroEmb K) := isEmbedding_graph continuous_const
  have H : ∀ x : K, pad f (zeroEmb x) = zeroEmb (f x) := by
    intro x; apply Prod.ext;
    · rfl
    · funext n; cases n <;> rfl
  refine ⟨⟨?_,hi,H,?_,?_,?_,?_⟩,(isCompact_range hi.continuous).isClosed,?_⟩
  · unfold pad
    refine Continuous.prodMk (hf.comp continuous_fst) ?_
    apply continuous_pi
    intro n
    cases n with
    | zero => exact continuous_const
    | succ n => exact (continuous_apply n).comp continuous_snd
  · rintro _ ⟨x,rfl⟩; exact ⟨_,(H x).symm⟩
  · obtain ⟨x⟩ := ‹Nonempty K›
    exact ⟨(x,fun _ => true),fun h => Bool.noConfusion ((zero_mem _).mp h 0)⟩
  · intro p hp h
    exact hp ((zero_mem p).2 fun n => (zero_mem _).1 h (n+1))
  · intro u hu hn; exact (hn (pad_no_ext f u hu)).elim
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨n,hn⟩ := ((flip_tends p).eventually (mem_interior_iff_mem_nhds.mp hp)).exists
    have h := (zero_mem _).1 hn n
    simp [flipAt,(zero_mem p).1 (interior_subset hp) n] at h
end FGP
