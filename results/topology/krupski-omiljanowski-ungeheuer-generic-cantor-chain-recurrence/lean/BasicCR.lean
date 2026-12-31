import Cycles
open scoped Topology
open Set Metric Filter Function Relation
namespace KOU
noncomputable section
universe u
variable {X : Type u} [MetricSpace X]

/-- Replace both endpoints of a finite chain by x, including length one. -/
theorem chain_replace {f g : X→X} {ε : ℝ} (hε : 0<ε) {n : ℕ} (hn : 0<n)
    (p : ℕ→X) (x : X) (hfirst : dist (f x) (f (p 0))<ε/4)
    (hlast : dist (p n) x<ε/4)
    (hmap : ∀ j<n, dist (f (p j)) (g (p j))<ε/4)
    (hstep : ∀ j<n, dist (g (p j)) (p (j+1))<ε/4) :
    TransGen (step f ε) x x := by
  let q (j : ℕ) := if j=0 ∨ j=n then x else p j
  have h0 : q 0=x := by simp [q]
  have he : q n=x := by simp [q]
  have hq (j : ℕ) (hj : j<n) : step f ε (q j) (q (j+1)) := by
    have H1 : dist (f (q j)) (f (p j))<ε/4 := by
      by_cases hj0 : j=0
      · subst j; simpa [q] using hfirst
      · simp [q,hj0,ne_of_lt hj]; linarith
    have H4 : dist (p (j+1)) (q (j+1))<ε/4 := by
      by_cases hj1 : j+1=n
      · simpa [q,hj1] using hlast
      · simp [q,hj1]; linarith
    have H2 := hmap j hj
    have H3 := hstep j hj
    have A := dist_triangle (f (q j)) (f (p j)) (q (j+1))
    have B := dist_triangle (f (p j)) (g (p j)) (q (j+1))
    have C := dist_triangle (g (p j)) (p (j+1)) (q (j+1))
    change dist (f (q j)) (q (j+1))<ε
    linarith
  simpa [h0,he] using path_transGen hn q hq

variable [CompactSpace X]

theorem noCR_neighborhood {f : C(X,X)} {x : X} (hx : x∉CR f) :
    ∃ η>0, ∃ d>0, ∀ h : C(X,X), dist h f<η → ∀ y, dist y x<d → y∉CR h := by
  change ¬∀ ε>0, TransGen (step f ε) x x at hx
  push_neg at hx
  obtain ⟨ε,hε,hbad⟩ := hx
  obtain ⟨d,hd,hud⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε/4) (by linarith)
  refine ⟨ε/4,by linarith,min d (ε/4),lt_min hd (by linarith),?_⟩
  intro h hh y hy hyR
  obtain ⟨n,hn,p,h0,he,hp⟩ := (CR_iff_path h y).mp hyR (ε/4) (by linarith)
  have hfirst : dist (f x) (f (p 0))<ε/4 := by
    rw [h0,dist_comm]
    exact hud (hy.trans_le (min_le_left _ _))
  have hlast : dist (p n) x<ε/4 := by rw [he]; exact hy.trans_le (min_le_right _ _)
  have hmap (j : ℕ) (_ : j<n) : dist (f (p j)) (h (p j))<ε/4 := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f:=h) (g:=f) _).trans_lt hh
  exact hbad (chain_replace hε hn p x hfirst hlast hmap hp)

theorem closedCR : ClosedCRPrior.{u} := by
  intro X iX iC f
  rw [← isOpen_compl_iff,Metric.isOpen_iff]
  intro x hx
  obtain ⟨η,hη,d,hd,H⟩ := noCR_neighborhood (f:=f) hx
  exact ⟨d,hd,fun y hy => H f (by simpa using hη) y hy⟩

theorem uscCR : USCPrior.{u} := by
  intro X iX iC f U hU hsub
  classical
  let S := Uᶜ
  have hS : IsCompact S := hU.isClosed_compl.isCompact
  have hnCR (x : S) : (x:X)∉CR f := fun h => x.property (hsub h)
  choose η hη d hd H using fun x : S => noCR_neighborhood (f:=f) (hnCR x)
  obtain ⟨P,hP⟩ := hS.elim_finite_subcover (fun x : S => ball (x:X) (d x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hd _)⟩)
  let I := {x : S // x∈P}
  obtain ⟨r,hr,hmin⟩ := finite_positive_lower (fun i : I => η i.val) (fun i => hη i.val)
  refine ⟨r,hr,?_⟩
  intro g hg x hx
  by_contra hb
  obtain ⟨z,hz,hxb⟩ := mem_iUnion₂.mp (hP hb)
  exact (H z g (hg.trans (hmin ⟨z,hz⟩)) x hxb) hx

theorem nonemptyCR : NonemptyCRPrior.{u} := by
  intro X iX iC iN f
  let x0 := Classical.choice iN
  obtain ⟨x,k,hk,hlim⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => f^[n] x0)
  refine ⟨x,?_⟩
  intro ε hε
  obtain ⟨d,hd,hud⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε/4) (by linarith)
  let δ := min d (ε/4)
  have hδ : 0<δ := lt_min hd (by linarith)
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp (hlim.eventually (ball_mem_nhds x hδ))
  let m := k N
  let n := k (N+1)-k N
  have hkn := hk (Nat.lt_succ_self N)
  have hn : 0<n := Nat.sub_pos_of_lt hkn
  have hmn : m+n=k (N+1) := by
    unfold m n
    omega
  let p (j : ℕ) := f^[m+j] x0
  have hfirst : dist (f x) (f (p 0))<ε/4 := by
    rw [dist_comm]
    apply hud
    have hh := hN N le_rfl
    change dist (f^[k N] x0) x<δ at hh
    simpa [p,m] using hh.trans_le (min_le_left d (ε/4))
  have hlast : dist (p n) x<ε/4 := by
    have hh := hN (N+1) (by omega)
    change dist (f^[k (N+1)] x0) x<δ at hh
    unfold p
    rw [hmn]
    exact hh.trans_le (min_le_right _ _)
  have hmap (j : ℕ) (_ : j<n) : dist (f (p j)) (f (p j))<ε/4 := by simp; linarith
  have hstep (j : ℕ) (_ : j<n) : dist (f (p j)) (p (j+1))<ε/4 := by
    have he : f (p j)=p (j+1) := by
      unfold p
      rw [← Function.iterate_succ_apply' (f: X→X) (m+j) x0]
      rfl
    rw [he,dist_self]
    linarith
  exact chain_replace hε hn p x hfirst hlast hmap hstep

theorem retractCR : RetractCRPrior.{u} := by
  intro X iX iC S hS r hfix g
  let F : X→X := fun x => (g (r x):X)
  have hr : UniformContinuous r := CompactSpace.uniformContinuous_of_continuous r.continuous
  apply Subset.antisymm
  · intro x hx
    have hmem : x∈S := by
      by_contra hno
      have hopen : IsOpen Sᶜ := hS.isOpen_compl
      obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen x hno
      obtain ⟨n,hn,p,_,he,hp⟩ := transGen_path (hx δ hδ)
      have H := hp (n-1) (by omega)
      have e : n-1+1=n := by omega
      rw [e,he] at H
      exact hball H (g (r (p (n-1)))).property
    let y : S := ⟨x,hmem⟩
    refine ⟨y,?_,rfl⟩
    intro ε hε
    obtain ⟨δ,hδ,hud⟩ := Metric.uniformContinuous_iff.mp hr ε hε
    have H : TransGen (step g ε) (r x) (r x) :=
      TransGen.lift r (fun a b hab => by
        change dist (g (r a)) (r b)<ε
        have hh := hud hab
        change dist (r (g (r a):X)) (r b)<ε at hh
        simpa [hfix] using hh) _ _ (hx δ hδ)
    have hEq : r x=y := hfix y
    simpa [hEq] using H
  · rintro x ⟨y,hy,rfl⟩
    exact CR_embed (e:=Subtype.val) (g:=g) (f:=F) uniformContinuous_subtype_val
      (fun z => by simp [F,hfix]) hy
end
end KOU
