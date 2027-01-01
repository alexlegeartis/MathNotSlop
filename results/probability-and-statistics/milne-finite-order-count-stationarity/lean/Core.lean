import Prior

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

lemma get_cluster (C:ClusterInput) {k m:ℕ} (d:(Fin k→ℝ)→ℝ) (hd:Controlled d)
    (mark:Fin k→Fin m) (w:Fin k→ℕ) : ∃ P:Process m,ClusterResult d mark w P :=
  C k m d hd (by unfold intensity; infer_instance) (withDensity_absolutelyContinuous _ _)
    (fun _ _ hA hb=>finite_touch hd hA hb) mark w

lemma shifted_zero {q:ℕ} (A:Fin q→Set ℝ) : shifted A 0=A := by
  ext r s
  simp [shifted]

lemma reference_strict (F:FddInput) {k m:ℕ} {mark:Fin k→Fin m} {w:Fin k→ℕ}
    {P:Process m} (H:ClusterResult base mark w P) : StrictStationary P := by
  intro q A hA t
  apply F m q P P H.point H.point t _ A hA
  intro B hB hb z hz
  rw [H.generating q B hB hb z hz,
    H.generating q (shifted B t) (shifted_meas B hB t) (bounded_shift hb t) z hz,
    exponent_base_shift]

lemma equality_p (F:FddInput) {m:ℕ} (p:ℕ)
    {mark:Fin (2^p)→Fin m} {w:Fin (2^p)→ℕ} {P Q:Process m}
    (HP:ClusterResult pert mark w P) (HQ:ClusterResult base mark w Q) : EqualOrder p P Q := by
  intro A hA
  have E:=F m p P Q HP.point HQ.point 0 (by
    intro B hB hb z hz
    rw [shifted_zero,HP.generating p B hB hb z hz,HQ.generating p B hB hb z hz,
      exponent_delta (by positivity) mark w B hB hb z hz,cancel_p p B hB mark w z,mul_zero,add_zero])
    A hA
  simpa only [shifted_zero] using E

lemma failure_next {m:ℕ} (p:ℕ)
    {mark:Fin (2^p)→Fin m} {w:Fin (2^p)→ℕ} {P:Process m}
    (HP:ClusterResult pert mark w P)
    (z:Fin m→Fin (p+1)→ℝ) (hz:OpenCube z)
    (HZ:∀ j r,z (mark j) r ^ w j=nodes j^(2^r.val)) :
    ¬Stationary (p+1) P := by
  intro HS
  let A:=witnessSets p
  let t:ℝ:=(2^p+1:ℕ)
  have hA:=witness_meas p
  have hb:=bounded_witness p
  have H:=HS A hA t
  have E:pgf P A z=pgf P (shifted A t) z:=by unfold pgf; rw [H]
  rw [HP.generating _ _ hA hb z hz,HP.generating _ _ (shifted_meas A hA t)
      (bounded_shift hb t) z hz,
    exponent_delta (by positivity) mark w A hA hb z hz,
    exponent_delta (by positivity) mark w (shifted A t) (shifted_meas A hA t)
      (bounded_shift hb t) z hz, exponent_base_shift,
    moment_translated_zero p mark w z t (le_refl _),mul_zero,add_zero] at E
  have H0:=Real.exp_injective E
  have Z:eps (2^p)*(moment (test mark w A z)).det=0:=by linarith
  exact witness_nonzero p mark w z HZ ((mul_eq_zero.mp Z).resolve_left (eps_pos _).ne')

def markedZ (p:ℕ) (j:Fin (2^p)) (r:Fin (p+1)) : ℝ := nodes j^(2^r.val)

lemma markedZ_cube (p:ℕ) : OpenCube (markedZ p) := by
  intro j r
  constructor
  · exact pow_pos (nodes_pos j) _
  · apply pow_lt_one₀ (nodes_pos j).le (nodes_lt_one j)
    positivity

def multiZ (p m:ℕ) (_j:Fin m) (r:Fin (p+1)) : ℝ := (1/2:ℝ)^(2^r.val)

lemma multiZ_cube (p m:ℕ) : OpenCube (multiZ p m) := by
  intro j r
  unfold multiZ
  constructor
  · positivity
  · apply pow_lt_one₀ <;> norm_num

def weights {k:ℕ} (j:Fin k) : ℕ := 2^j.val

lemma multi_weights (p:ℕ) (j:Fin (2^p)) (r:Fin (p+1)) :
    multiZ p 1 0 r ^ weights j=nodes j^(2^r.val) := by
  simp only [multiZ,weights,nodes,← pow_mul]
  rw [Nat.mul_comm]

lemma marked_witness (p:ℕ) (j:Fin (2^p)) (r:Fin (p+1)) :
    markedZ p j r ^ (1:ℕ)=nodes j^(2^r.val):=by simp [markedZ]

/-- Exactly the p-order and next-order separation, with actual PRM pushforward
    and all basic process properties. -/
theorem marked_separation (C:ClusterInput) (F:FddInput) (p:ℕ) :
    ∃ P Q:Process (2^p),
      ClusterResult pert id (fun _=>1) P ∧ ClusterResult base id (fun _=>1) Q ∧
      EqualOrder p P Q ∧ StrictStationary Q ∧ Stationary p P ∧ ¬Stationary (p+1) P := by
  obtain ⟨P,HP⟩:=get_cluster C pert (pert_controlled (2^p)) id (fun _=>1)
  obtain ⟨Q,HQ⟩:=get_cluster C base (base_controlled (2^p)) id (fun _=>1)
  have E:=equality_p F p HP HQ
  have S:=reference_strict F HQ
  exact ⟨P,Q,HP,HQ,E,S,eqOrder_stationary E (S p),
    failure_next p HP (markedZ p) (markedZ_cube p) (marked_witness p)⟩

theorem scalar_separation (C:ClusterInput) (F:FddInput) (p:ℕ) :
    ∃ P Q:Process 1,
      ClusterResult pert (fun _:Fin (2^p)=>0) weights P ∧
      ClusterResult base (fun _:Fin (2^p)=>0) weights Q ∧
      EqualOrder p P Q ∧ StrictStationary Q ∧ Stationary p P ∧ ¬Stationary (p+1) P := by
  obtain ⟨P,HP⟩:=get_cluster C pert (pert_controlled (2^p)) (fun _=> (0:Fin 1)) weights
  obtain ⟨Q,HQ⟩:=get_cluster C base (base_controlled (2^p)) (fun _=> (0:Fin 1)) weights
  have E:=equality_p F p HP HQ
  have S:=reference_strict F HQ
  exact ⟨P,Q,HP,HQ,E,S,eqOrder_stationary E (S p),
    failure_next p HP (multiZ p 1) (multiZ_cube p 1) (multi_weights p)⟩

end
end MFC

