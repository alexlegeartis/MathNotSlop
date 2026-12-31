import Sampling
open Set Function MeasureTheory Filter
open scoped BigOperators ENNReal
namespace BinaryTwoBlock
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (ν : Measure Y) [IsProbabilityMeasure ν]

-- A positive product-measure event remains positive when a coordinate is replicated.
def starEvent (R : ℕ) (E : Set (X×Y)) : Set ((Fin R→X)×Y) :=
  {p | ∀ i : Fin R,(p.1 i,p.2)∈E}
theorem star_measurable (R : ℕ) {E : Set (X×Y)} (hE : MeasurableSet E) :
    MeasurableSet (starEvent R E) := by
  have he : starEvent R E = ⋂ i : Fin R,(fun p : (Fin R→X)×Y=>(p.1 i,p.2)) ⁻¹' E := by ext x; simp [starEvent]
  rw [he]
  exact MeasurableSet.iInter fun i=>((measurable_pi_apply i).comp measurable_fst |>.prodMk measurable_snd) hE

theorem star_positive (R : ℕ) {E : Set (X×Y)} (hE : MeasurableSet E)
    (hp : 0 < (μ.prod ν) E) : 0 < ((iid μ (Fin R)).prod ν) (starEvent R E) := by
  have hm := star_measurable R hE
  by_contra! h
  have hz : ((iid μ (Fin R)).prod ν) (starEvent R E)=0 := le_antisymm h bot_le
  rw [Measure.prod_apply_symm hm,lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)] at hz
  have he (y : Y) : ((fun x : Fin R→X=>(x,y)) ⁻¹' starEvent R E) =
      Set.pi univ (fun _ : Fin R=>(fun x : X=>(x,y)) ⁻¹' E) := by
    ext x; simp [starEvent]
  have hae : (fun y=>μ ((fun x : X=>(x,y)) ⁻¹' E)) =ᵐ[ν] 0 := by
    filter_upwards [hz] with y hy
    change iid μ (Fin R) ((fun x : Fin R→X=>(x,y)) ⁻¹' starEvent R E)=0 at hy
    rw [he,iid,Measure.pi_pi] at hy
    by_contra h0
    exact (Finset.prod_ne_zero_iff.mpr (fun _ _=>h0)) hy
  have hzero : (μ.prod ν) E=0 := by
    rw [Measure.prod_apply_symm hE,lintegral_eq_zero_iff (measurable_measure_prodMk_right hE)]
    exact hae
  rw [hzero] at hp
  exact (lt_irrefl _ hp)

-- Split off coordinate zero by the actual finite-product measure equivalence.
theorem iid_cons (n : ℕ) :
    MeasurePreserving (fun p : X×(Fin n→X)=>Fin.cons p.1 p.2)
      (μ.prod (iid μ (Fin n))) (iid μ (Fin (n+1))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>X) (0 : Fin (n+1))
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) 0).symm e
  have he : ⇑e.symm = (fun p : X×(Fin n→X)=>Fin.cons p.1 p.2) := by
    funext p
    change @Fin.insertNth n (fun _=>X) 0 p.1 p.2=@Fin.cons n (fun _=>X) p.1 p.2
    exact Fin.insertNth_zero' _ _
  rw [he] at h
  exact h

def gridEvent (n R : ℕ) (E : Set (Fin n→X)) : Set (Fin n→Fin R→X) :=
  {x | ∀ c : Fin n→Fin R,(fun i=>x i (c i))∈E}

theorem grid_measurable (n R : ℕ) {E : Set (Fin n→X)} (hE : MeasurableSet E) :
    MeasurableSet (gridEvent n R E) := by
  have he : gridEvent n R E = ⋂ c : Fin n→Fin R,(fun x : Fin n→Fin R→X=>fun i=>x i (c i)) ⁻¹' E := by ext x; simp [gridEvent]
  rw [he]
  exact MeasurableSet.iInter fun c=> (measurable_pi_lambda _ fun i=>(measurable_pi_apply (c i)).comp (measurable_pi_apply i)) hE

-- For every positive measurable E, the complete R-by-...-by-R rectangular grid in E
-- has positive joint measure. This proves the replication step without regular conditional laws.
theorem grid_positive (R n : ℕ) {E : Set (Fin n→X)} (hE : MeasurableSet E)
    (hp : 0 < iid μ (Fin n) E) :
    0 < iid (iid μ (Fin R)) (Fin n) (gridEvent n R E) := by
  induction n with
  | zero=>
    have hne : E.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hp
      exact lt_irrefl _ hp
    obtain ⟨x,hx⟩ := hne
    have hu : E=univ := by
      apply eq_univ_of_forall
      intro y
      have he : y=x := by funext i; exact Fin.elim0 i
      rwa [he]
    rw [hu]
    have he : gridEvent 0 R (univ : Set (Fin 0→X))=univ := by ext x; simp [gridEvent]
    rw [he]
    simp
  | succ n ih=>
    let E' : Set (X×(Fin n→X)) := (fun p=>Fin.cons p.1 p.2) ⁻¹' E
    have hE' : MeasurableSet E' := (iid_cons μ n).measurable hE
    have hp' : 0 < (μ.prod (iid μ (Fin n))) E' := by
      change 0 < (μ.prod (iid μ (Fin n))) ((fun p=>Fin.cons p.1 p.2) ⁻¹' E)
      rw [(iid_cons μ n).measure_preimage hE.nullMeasurableSet]
      exact hp
    let S := starEvent R E'
    have hS : MeasurableSet S := star_measurable R hE'
    have hs : 0 < ((iid μ (Fin R)).prod (iid μ (Fin n))) S := star_positive μ (iid μ (Fin n)) R hE' hp'
    let F : Set ((Fin R→X)×(Fin n→Fin R→X)) := {p |
      ∀ c : Fin n→Fin R,(p.1,fun i=>p.2 i (c i))∈S}
    have hF : MeasurableSet F := by
      have he : F = ⋂ c : Fin n→Fin R,(fun p : (Fin R→X)×(Fin n→Fin R→X)=>(p.1,fun i=>p.2 i (c i))) ⁻¹' S := by ext x; simp [F]
      rw [he]
      apply MeasurableSet.iInter
      intro c
      exact (measurable_fst.prodMk (measurable_pi_lambda _ fun i=>
        (measurable_pi_apply (c i)).comp ((measurable_pi_apply i).comp measurable_snd))) hS
    have hFpos : 0 < ((iid μ (Fin R)).prod (iid (iid μ (Fin R)) (Fin n))) F := by
      by_contra! h
      have hz : ((iid μ (Fin R)).prod (iid (iid μ (Fin R)) (Fin n))) F=0 := le_antisymm h zero_le

      rw [Measure.prod_apply hF,lintegral_eq_zero_iff (measurable_measure_prodMk_left hF)] at hz
      have hae : (fun p=>(iid μ (Fin n)) ((fun q : Fin n→X=>(p,q)) ⁻¹' S)) =ᵐ[iid μ (Fin R)] 0 := by
        filter_upwards [hz] with x hx
        change iid (iid μ (Fin R)) (Fin n) ((fun y : Fin n→Fin R→X=>(x,y)) ⁻¹' F)=0 at hx
        have hsec : ((fun y : Fin n→Fin R→X=>(x,y)) ⁻¹' F) =
            gridEvent n R ((fun q : Fin n→X=>(x,q)) ⁻¹' S) := by ext y; rfl
        rw [hsec] at hx
        by_contra h0
        have hm : MeasurableSet ((fun q : Fin n→X=>(x,q)) ⁻¹' S) :=
          (measurable_const.prodMk measurable_id) hS
        exact (ne_of_gt (ih hm (pos_iff_ne_zero.mpr h0))) hx
      have hzero : ((iid μ (Fin R)).prod (iid μ (Fin n))) S=0 := by
        rw [Measure.prod_apply hS,lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)]
        exact hae
      rw [hzero] at hs
      exact lt_irrefl _ hs
    have he : (fun p : (Fin R→X)×(Fin n→Fin R→X)=>Fin.cons p.1 p.2) ⁻¹'
        gridEvent (n+1) R E = F := by
      ext p
      simp only [mem_preimage,gridEvent,mem_setOf_eq,F,S,starEvent,E']
      constructor
      · intro hall c i
        have h := hall (Fin.cons i c)
        have he : (fun j=>(@Fin.cons n (fun _=>Fin R→X) p.1 p.2 j) ((@Fin.cons n (fun _=>Fin R) i c j))) =
            Fin.cons (p.1 i) (fun j=>p.2 j (c j)) := by
          funext j
          refine Fin.cases ?_ (fun k=>?_) j <;> simp
        rwa [he] at h
      · intro hall c
        have h := hall (fun j=>c j.succ) (c 0)
        have he : (fun j=>(@Fin.cons n (fun _=>Fin R→X) p.1 p.2 j) (c j)) =
            Fin.cons (p.1 (c 0)) (fun j=>p.2 j (c j.succ)) := by
          funext j
          refine Fin.cases ?_ (fun k=>?_) j <;> simp
        rw [he]
        exact h
    have hm := iid_cons (iid μ (Fin R)) n
    have he' := hm.measure_preimage (grid_measurable (n+1) R hE).nullMeasurableSet
    rw [he] at he'
    rw [←he']
    exact hFpos

#print axioms grid_positive
end BinaryTwoBlock
