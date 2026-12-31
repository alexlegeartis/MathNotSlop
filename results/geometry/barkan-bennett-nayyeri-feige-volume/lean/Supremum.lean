import Bounds
import Projection
namespace BBN
open Set Finset
open scoped BigOperators

variable {Y : Type*} [PseudoMetricSpace Y]

def TupleContract {d : Nat} (s : Fin (d+1)→Y) (p : Fin (d+1)→ED d) : Prop :=
    ∀ i j, dist (p i) (p j)≤dist (s i) (s j)

noncomputable def intrinsicValues (d : Nat) (s : Fin (d+1)→Y) : Set ℝ :=
    {v | ∃ p : Fin (d+1)→ED d, TupleContract s p ∧ v=volume p}

noncomputable def ambientValues (d : Nat) (s : Fin (d+1)→Y) : Set ℝ :=
    {v | ∃ f : Y→ED d, Contract f ∧ v=volume (f ∘ s)}

noncomputable def IV (d : Nat) (s : Fin (d+1)→Y) : ℝ := sSup (intrinsicValues d s)
noncomputable def AV (d : Nat) (s : Fin (d+1)→Y) : ℝ := sSup (ambientValues d s)

theorem ambientValues_subset (d : Nat) (s : Fin (d+1)→Y) :
    ambientValues d s⊆intrinsicValues d s := by
  rintro v ⟨f,hf,rfl⟩
  exact ⟨f ∘ s, fun i j=>hf _ _,rfl⟩

theorem intrinsic_nonempty (d : Nat) (s : Fin (d+1)→Y) :
    (intrinsicValues d s).Nonempty := by
  refine ⟨_, fun _=>0,?_ ,rfl⟩
  intro i j
  simp

theorem ambient_nonempty (d : Nat) (s : Fin (d+1)→Y) :
    (ambientValues d s).Nonempty := ⟨_,fun _=>0,contract_const _,rfl⟩

theorem intrinsic_bdd (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    BddAbove (intrinsicValues d s) := by
  let C := ∑ i : Fin d, (dist (s i.succ) (s 0))^2
  have hC : 0≤C := sum_nonneg (fun _ _=>sq_nonneg _)
  refine ⟨Real.sqrt ((C/(d:ℝ))^d)/(Nat.factorial d:ℝ),?_⟩
  rintro v ⟨p,hp,rfl⟩
  apply volume_gram_bound d hd p C hC
  apply sum_le_sum
  intro i hi
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa [edges,dist_eq_norm] using hp i.succ 0

theorem ambient_bdd (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    BddAbove (ambientValues d s) := (intrinsic_bdd d hd s).mono (ambientValues_subset d s)

theorem IV_le (d : Nat) (s : Fin (d+1)→Y) (M : ℝ)
    (h : ∀ p : Fin (d+1)→ED d, TupleContract s p → volume p≤M) : IV d s≤M := by
  apply csSup_le (intrinsic_nonempty d s)
  rintro v ⟨p,hp,rfl⟩
  exact h p hp

theorem AV_le (d : Nat) (s : Fin (d+1)→Y) (M : ℝ)
    (h : ∀ f : Y→ED d, Contract f → volume (f ∘ s)≤M) : AV d s≤M := by
  apply csSup_le (ambient_nonempty d s)
  rintro v ⟨f,hf,rfl⟩
  exact h f hf

theorem volume_le_IV (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y)
    (p : Fin (d+1)→ED d) (hp : TupleContract s p) : volume p≤IV d s :=
  le_csSup (intrinsic_bdd d hd s) ⟨p,hp,rfl⟩

theorem volume_le_AV (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y)
    (f : Y→ED d) (hf : Contract f) : volume (f ∘ s)≤AV d s :=
  le_csSup (ambient_bdd d hd s) ⟨f,hf,rfl⟩

theorem AV_le_IV (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) : AV d s≤IV d s := by
  apply AV_le
  intro f hf
  exact volume_le_IV d hd s (f ∘ s) (fun i j=>hf _ _)

theorem AV_nonneg (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) : 0≤AV d s :=
  (volume_nonneg (fun _ : Fin (d+1)=>(0:ED d))).trans
    (volume_le_AV d hd s (fun _=>0) (contract_const _))

theorem IV_nonneg (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) : 0≤IV d s :=
  (AV_nonneg d hd s).trans (AV_le_IV d hd s)

-- Any real Hilbert-space target is admissible and compresses to the same volume.
theorem arbitrary_volume_le_AV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) (f : Y→E) (hf : Contract f) :
    volume (f ∘ s)≤AV d s := by
  obtain ⟨g,hg,he⟩ := contract_reduce d hd f hf s
  rw [←he]
  exact volume_le_AV d hd s g hg

theorem arbitrary_tuple_le_IV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) (p : Fin (d+1)→E)
    (hp : ∀ i j, dist (p i) (p j)≤dist (s i) (s j)) : volume p≤IV d s := by
  -- Apply Hilbert compression on the tuple's index set with pullback pseudometric.
  letI : PseudoMetricSpace (Fin (d+1)) := PseudoMetricSpace.induced s inferInstance
  have hpc : Contract p := hp
  obtain ⟨g,hg,he⟩ := contract_reduce d hd p hpc id
  change volume g=volume p at he
  rw [←he]
  exact volume_le_IV d hd s g hg

theorem AV_restrict {Z : Type*} [PseudoMetricSpace Z] (d : Nat) (hd : 0<d)
    (e : Y→Z) (he : Contract e) (s : Fin (d+1)→Y) :
    AV d (e ∘ s)≤AV d s := by
  apply AV_le
  intro f hf
  exact volume_le_AV d hd s (f ∘ e) (fun x y=>(hf _ _).trans (he _ _))

theorem IV_eq_AV_range {d : Nat} (hd : 0<d) (s : Fin (d+1)→Y) :
    IV d s=AV d (fun i=> (⟨s i,⟨i,rfl⟩⟩ : Set.range s)) := by
  classical
  let t : Fin (d+1)→Set.range s := fun i=>⟨s i,⟨i,rfl⟩⟩
  change IV d s=AV d t
  apply le_antisymm
  · apply IV_le
    intro p hp
    let chooseI : Set.range s→Fin (d+1) := fun y => Classical.choose y.property
    have H (y : Set.range s) : s (chooseI y)=y := Classical.choose_spec y.property
    let f : Set.range s→ED d := fun y=>p (chooseI y)
    have hf : Contract f := by
      intro x y
      change dist (p (chooseI x)) (p (chooseI y))≤dist (x:Y) (y:Y)
      simpa only [H] using hp (chooseI x) (chooseI y)
    have he : f ∘ t=p := by
      funext i
      apply dist_eq_zero.mp
      apply le_antisymm _ dist_nonneg
      have hh := hp (chooseI (t i)) i
      change dist (p (chooseI (t i))) (p i)≤_
      rw [H] at hh
      simpa [t] using hh
    rw [←he]
    exact volume_le_AV d hd t f hf
  · apply AV_le
    intro f hf
    exact volume_le_IV d hd s (f ∘ t) (fun i j=>hf (t i) (t j))

#print axioms IV_eq_AV_range
#print axioms arbitrary_volume_le_AV
end BBN
