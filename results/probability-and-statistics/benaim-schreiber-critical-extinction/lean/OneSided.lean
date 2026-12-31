import Factor
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem probability_factor (μ : Measure Ω) (ν : Measure Ξ) (T : Ω→Ω) (S : Ξ→Ξ)
    (p : Ω→Ξ) (hp : MeasurePreserving p μ ν) (hcomm : ∀e,p (T e)=S (p e))
    (hS : Measurable S) (A : Ξ→Vec ι→Mat ι) (hm : BorelMat A) (x : Vec ι)
    (h : TendstoInMeasure μ (fun n : ℕ=>fun e=>traj T (liftA p A) n e x) atTop 0) :
    TendstoInMeasure ν (fun n : ℕ=>fun e=>traj S A n e x) atTop 0 := by
  intro ε hε
  have he := h ε hε
  have heq : ∀ n : ℕ,μ {e|ε≤edist (traj T (liftA p A) n e x) (0:Vec ι)}=
      ν {e|ε≤edist (traj S A n e x) (0:Vec ι)} := by
    intro n
    let s : Set Ξ := {e|ε≤edist (traj S A n e x) (0:Vec ι)}
    have hf : Measurable (fun e=>traj S A n e x) :=
      (traj_measurable S hS A hm n).comp (measurable_id.prodMk measurable_const)
    have hs : MeasurableSet s := measurableSet_le measurable_const (hf.edist measurable_const)
    have hpre : p ⁻¹' s={e|ε≤edist (traj T (liftA p A) n e x) (0:Vec ι)} := by
      ext e; simp [s,Set.mem_preimage,traj_factor T S p hcomm A]
    rw [← hpre]
    exact hp.measure_preimage hs.nullMeasurableSet
  convert he using 1
  funext n
  exact (heq n).symm

theorem A5_factor (p : Ω→Ξ) (A : Ξ→Vec ι→Mat ι) (h5 : A5 A) :
    A5 (liftA p A) := by
  refine ⟨?_,?_⟩
  · intro e y hy i j l; exact h5.1 (p e) y hy i j l
  · intro i
    obtain ⟨j,l,hjl⟩ := h5.2 i
    exact ⟨j,l,fun e y hy=>hjl (p e) y hy⟩

/-- All source assumptions transfer to any stationary invertible extension
with the same forward law; final probability assertion descends.
The A4 logarithmic moment need not be re-used or transferred, because
critical_bounded_extinction uses only its Borel/continuity consequences. -/
theorem critical_factor (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) (T : Ω ≃ᵐ Ω)
    (S : Ξ→Ξ) (hS : Measurable S) (p : Ω→Ξ) (hp : MeasurePreserving p μ ν)
    (hcomm : ∀e,p (T e)=S (p e)) (hT : MeasurePreserving T μ μ) (hE : ErgodicOn μ T)
    (A : Ξ→Vec ι→Mat ι) (hA : ∀e x,NN x→MNN (A e x))
    (h2 : A2 ν A) (h3 : A3Map ν S A) (hm : BorelMat A)
    (hf : ∀e,ContinuousOn (pop A e) (cone (ι:=ι))) (h5 : A5 A)
    (hcrit : critGrowthMap ν S (fun e=>A e 0))
    (hP4 : Prop4Input (ι:=ι) μ T) (hEP : EPInput (ι:=ι) μ T.symm) (hBirk : BirkhoffInput μ T) :
    ∀ x,NN x→(∀ᵐω ∂μ,Tendsto (fun n=>pull T (liftA p A) x n ω) atTop (𝓝 0)) ∧
      TendstoInMeasure ν (fun n : ℕ=>fun e=>traj S A n e x) atTop 0 := by
  intro x hx
  let B:=liftA p A
  have hB : ∀e x,NN x→MNN (B e x) := fun e=>hA (p e)
  have hm' : BorelMat B := Borel_factor p hp.measurable A hm
  have hf' : ∀e,ContinuousOn (pop B e) (cone (ι:=ι)) := fun e=>hf (p e)
  have hc' : A5 B := A5_factor p A h5
  have hprim := A3_factor μ ν T S p hp hcomm A h3
  have hcrit' : critGrowth μ T (fun e=>B e 0) :=
    critGrowth_factor μ ν T S p hp hcomm (fun e=>A e 0) hcrit
  have hb := hP4 hT hE B hB (A2_factor μ ν p hp A h2) x hx
  obtain ⟨hpb,hfw⟩ := critical_bounded_extinction μ T hT hE B hB hm' hf' hprim hc' hcrit' hEP hBirk x hx hb
  exact ⟨hpb,probability_factor μ ν T S p hp hcomm hS A hm x hfw⟩
end
end BS
