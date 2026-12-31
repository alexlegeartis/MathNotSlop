import GenericTop
import ParityFinal
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def allocLaw (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (n m : ℕ) (hz : 0<Z w n m m) : DLaw (Row n m) := by
  let f : Row n m→ℝ := fun x => if total x=m then wt w x/Z w n m m else 0
  have H (x : Row n m) : 0≤f x := by unfold f; split_ifs; exact div_nonneg (wt_nonneg _ hw x) hz.le; rfl
  refine ⟨fun x=>ENNReal.ofReal (f x),?_⟩
  rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun x _ => H x)]
  have E : ∑ x : Row n m,f x=1 := by
    unfold f
    rw [← sum_filter,← sum_div]
    change Z w n m m/Z w n m m=1
    exact div_self hz.ne'
  rw [E,ENNReal.ofReal_one]

def rowValues {n m : ℕ} (x : Row n m) : Fin n→ℕ := fun i=>(x i).val
def allocValues (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (n m : ℕ) (hz : 0<Z w n m m) : DLaw (Fin n→ℕ) :=
  push (allocLaw w hw n m hz) rowValues

def allocTop (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (n m j : ℕ) (hz : 0<Z w n m m) : DLaw (Fin j→ℕ) :=
  push (allocValues w hw n m hz) (fun x=>topVector x j)

/-- Janson v1 Example 10.2 p32 and equations (10.4), (10.5), (10.9),
    Lemma 4.1: equivalent probability weights give the same conditional
    allocation. The independent tilted row has positive conditioning mass
    exactly when the finite weighted partition is positive. Standard source
    model identity only, no extrema claim. -/
def AllocationEquivPrior : Prop :=
  ∀ (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (t : ℝ) (ht : TiltOK w t)
    (n m : ℕ) (hz : 0<Z w n m m),
    ∃ hm : sumMass (tilt w hw h0 t ht) n m≠0,
      allocValues w hw n m hz=cond (iid (tilt w hw h0 t ht) n) {x|sumValue x=m} hm

theorem allocation_top_bridge (prior : AllocationEquivPrior)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (t : ℝ) (ht : TiltOK w t)
    (n m j : ℕ) (hz : 0<Z w n m m) :
    ∃ hm : sumMass (tilt w hw h0 t ht) n m≠0,
      allocTop w hw n m j hz=conditionedTop (tilt w hw h0 t ht) n m j hm := by
  obtain ⟨hm,h⟩ := prior w hw h0 t ht n m hz
  exact ⟨hm,congrArg (fun p : DLaw (Fin n→ℕ)=>push p (fun x=>topVector x j)) h⟩

def WeightSpan (w : ℕ→ℝ) (g : ℕ) : Prop :=
  0<g ∧ (∀ k,0<w k→g∣k) ∧ ∀ d : ℕ,0<d→(∀ k,0<w k→d∣k)→d∣g

theorem tilt_pos_iff (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (t : ℝ) (ht : TiltOK w t) (k : ℕ) :
    tilt w hw h0 t ht k≠0 ↔ 0<w k := by
  rw [← pos_iff_ne_zero,tilt_mass,ENNReal.ofReal_pos]
  constructor
  · intro h
    by_contra! h'
    have hz : w k=0 := le_antisymm h' (hw k)
    simp [hz] at h
  · intro h
    exact div_pos (mul_pos h (pow_pos ht.1 _)) (Phi_pos w hw h0 ht)

theorem tilt_span (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (t : ℝ) (ht : TiltOK w t)
    {g : ℕ} (hg : WeightSpan w g) : Span (tilt w hw h0 t ht) g := by
  refine ⟨hg.1,?_,?_⟩
  · intro k hk; exact hg.2.1 k ((tilt_pos_iff w hw h0 t ht k).mp hk)
  · intro d hd hlat
    exact hg.2.2 d hd (fun k hk=>hlat k ((tilt_pos_iff w hw h0 t ht k).mpr hk))

/-- Known scalar tilted-law continuity and moment bounds in Janson v1:
    Lemmas 3.1,4.2,12.2, proof of Lemma 13.3 pp54–55 and proof of
    Theorem 18.7 pp95–96. If below the boundary, uniform exponential
    moments at a slightly larger parameter; if approaching boundary from
    below, dominance by the finite-square boundary law. This premise
    supplies only ordinary one-variable probability-law regularity. -/
def TiltRegularityPrior : Prop :=
  ∀ (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0)
    (tau : ℝ) (ht : TiltOK w tau) (T : ℕ→ℝ) (hT : ∀ n,TiltOK w (T n)),
    Tendsto T atTop (𝓝 tau) →
    (∀ n,T n≤tau ∨ ∃ u : ℝ,T n<u ∧ tau<u ∧ TiltOK w u) →
    (∀ n,squareTail (tilt w hw h0 (T n) (hT n)) 0≠⊤) →
    squareTail (tilt w hw h0 tau ht) 0≠⊤ →
    (∀ k,Tendsto (fun n=>(tilt w hw h0 (T n) (hT n) k).toReal) atTop (𝓝 (tilt w hw h0 tau ht k).toReal)) ∧
    UIsq (fun n=>tilt w hw h0 (T n) (hT n))

theorem source_regular (prior : TiltRegularityPrior) (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0)
    (hu : ∀ H : ℕ, ∃ k,H≤k∧0<w k) (g : ℕ) (hg : WeightSpan w g)
    (tau : ℝ) (ht : TiltOK w tau) (T : ℕ→ℝ) (hT : ∀ n,TiltOK w (T n))
    (hTc : Tendsto T atTop (𝓝 tau))
    (hdom : ∀ n,T n≤tau ∨ ∃ u : ℝ,T n<u ∧ tau<u ∧ TiltOK w u)
    (hfinite : ∀ n,squareTail (tilt w hw h0 (T n) (hT n)) 0≠⊤)
    (hs : squareTail (tilt w hw h0 tau ht) 0≠⊤) (hv : 0<varianceR (tilt w hw h0 tau ht)) :
    RegularRows (fun n=>tilt w hw h0 (T n) (hT n)) (tilt w hw h0 tau ht) g := by
  obtain ⟨hp,hui⟩ := prior w hw h0 tau ht T hT hTc hdom hfinite hs
  refine ⟨?_,(tilt_pos_iff w hw h0 tau ht 0).mpr h0,tilt_span w hw h0 tau ht hg,?_,hp,hfinite,hs,hui,hv⟩
  · intro H
    obtain ⟨k,hk,hpk⟩ := hu H
    exact ⟨k,hk,(tilt_pos_iff w hw h0 tau ht k).mpr hpk⟩
  · intro n
    exact (tilt_span w hw h0 (T n) (hT n) hg).2.1

theorem pinned_source_central (hLLT : LLTPrior) (hreg : TiltRegularityPrior) (halloc : AllocationEquivPrior)
    (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0) (hu : ∀ H : ℕ,∃ k,H≤k∧0<w k)
    (g : ℕ) (hg : WeightSpan w g) (tau : ℝ) (ht : TiltOK w tau)
    (T : ℕ→ℝ) (hT : ∀ n,TiltOK w (T n)) (hTc : Tendsto T atTop (𝓝 tau))
    (hdom : ∀ n,T n≤tau ∨ ∃ u : ℝ,T n<u ∧ tau<u ∧ TiltOK w u)
    (hfinite : ∀ n,squareTail (tilt w hw h0 (T n) (hT n)) 0≠⊤)
    (hs : squareTail (tilt w hw h0 tau ht) 0≠⊤) (hv : 0<varianceR (tilt w hw h0 tau ht))
    (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n) (hz : ∀ n,0<Z w n (m n) (m n))
    (hc : Tendsto (centralOffset (fun n=>tilt w hw h0 (T n) (hT n)) m) atTop (𝓝 0))
    {den : ℝ} (hd : 0<den) (hdens : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 den))
    (j : ℕ) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop,TVClose (topLaw (tilt w hw h0 (T n) (hT n)) n j) (allocTop w hw n (m n) j (hz n)) (ENNReal.ofReal ε) := by
  let P := fun n=>tilt w hw h0 (T n) (hT n)
  have R := source_regular hreg w hw h0 hu g hg tau ht T hT hTc hdom hfinite hs hv
  choose hmass hEq using fun n=>allocation_top_bridge halloc w hw h0 (T n) (hT n) n (m n) j (hz n)
  filter_upwards [pinned_generic_top hLLT R m hdiv hmass hc hd hdens j ε he] with n hn
  rwa [← hEq n] at hn

end
end Janson

