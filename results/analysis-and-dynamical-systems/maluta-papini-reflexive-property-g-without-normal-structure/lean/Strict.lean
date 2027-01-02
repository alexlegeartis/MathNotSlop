import Witness
import Coords
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
universe u v
variable {H : Type u} {I : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Infinite I]
/-- Classical weak compactness of bounded closed convex subsets of a Hilbert space times ℝ.
Brezis, Functional Analysis, Thm 3.17 and Cor 3.22 (with Thm 3.7).
The finer filter is the common refinement with the neighborhoods of a cluster point. -/
def WeakCompactness (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ C : Set (H × ℝ), IsClosed C → Convex ℝ C → (∃ M : ℝ, ∀ a∈C, ‖a‖ ≤ M) →
  ∀ (J : Type u) (f : Filter J), NeBot f → ∀ a : J → H × ℝ, (∀ j, a j ∈ C) →
  ∃ b∈C, ∃ g : Filter J, g≤f ∧ NeBot g ∧
    (∀ y : H, Tendsto (fun j => inner ℝ ((a j).1-b.1) y) g (𝓝 0)) ∧
    Tendsto (fun j => (a j).2-b.2) g (𝓝 0)
variable {e : I → H} (he : Orthonormal ℝ e)
include he
lemma bound_C {C : Set (H × ℝ)} {D : ℝ} (hne : C.Nonempty)
    (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D) : ∃ M:ℝ,∀ a∈C,‖a‖≤M := by
  obtain ⟨b,hb⟩ := hne
  refine ⟨2*D+‖b‖,?_⟩
  intro a ha
  have B := norm_add_le (a-b) b
  rw [sub_add_cancel] at B
  linarith [N_lower (e:=e) (a-b),diam a ha b hb]
omit he in
lemma weak_F_zero {J : Type u} (g : Filter J) (z : J → H)
    (h : ∀ y : H, Tendsto (fun j => inner ℝ (z j) y) g (𝓝 0))
    {m : ℕ} (u : Fin m ↪ I) :
    Tendsto (fun j => F e u (z j)) g (𝓝 0) := by
  have B := tendsto_finsetSum (Finset.univ : Finset (Fin m))
    (fun r _ => (h (e (u r))).const_mul (weight r.val))
  simpa [F,coord] using B
lemma not_bad_radius (wc : WeakCompactness H) {C : Set (H × ℝ)} {D : ℝ} (hD : 0<D)
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D) :
    ¬ BadRadius e C D := by
  classical
  intro bad
  obtain ⟨w,hw⟩ := negative_net he hD hne hconv diam bad
  let a : J C → H × ℝ := fun j => (w j).a
  obtain ⟨b,hb,g,hg,hneG,hweak,ht⟩ :=
    wc C hclosed hconv (bound_C he hne diam) (J C) atTop inferInstance a (fun j => (w j).a.property)
  letI : NeBot g := hneG
  let η : ℝ := D/4
  have hη : 0 < η := by dsimp [η]; positivity
  have hfresh : ∀ᶠ j in g, ∃ i : I, coord e ((a j).1-b.1) i ≤ -η := by
    have H := (hw b hb (D/4) (by positivity)).filter_mono hg
    filter_upwards [H,ht.eventually (gt_mem_nhds (show (0:ℝ)<D/4 by positivity))] with j hj hjt
    change D-D/4 < -L e (w j).u (a j-b) at hj
    have hF : D/2 < -F e (w j).u ((a j).1-b.1) := by
      unfold L at hj
      simp only [Prod.fst_sub,Prod.snd_sub] at hj
      linarith
    obtain ⟨r,hr⟩ := fresh_coord (w j).u ((a j).1-b.1) hD hF
    exact ⟨(w j).u r,hr⟩
  let i0 : I := Classical.choice (inferInstance : Nonempty I)
  let κ : J C → I := fun j => if h : ∃ i : I, coord e ((a j).1-b.1) i ≤ -η then Classical.choose h else i0
  have hκ : ∀ᶠ j in g, coord e ((a j).1-b.1) (κ j) ≤ -η := by
    filter_upwards [hfresh] with j hj
    simp only [κ,dif_pos hj]
    exact Classical.choose_spec hj
  have havoid (i : I) : ∀ᶠ j in g, κ j ≠ i := by
    filter_upwards [hκ,(hweak (e i)).eventually (lt_mem_nhds (show -η<0 by linarith))] with j hj hj'
    intro eq
    rw [eq] at hj
    exact (not_lt_of_ge hj) hj'
  have hcof : Tendsto κ g cofinite := by
    intro S hS
    have hfin : Sᶜ.Finite := hS
    have hh := hfin.eventually_all.2 (fun i _ => havoid i)
    change ∀ᶠ j in g, κ j ∈ S
    exact hh.mono fun j hj => by
      by_contra hn
      exact hj (κ j) hn rfl
  let R : ℕ := 1025
  let ε : ℝ := weight R * η/32
  have hε : 0 < ε := by dsimp [ε]; positivity [weight_pos R]
  obtain ⟨p,hp,k,u,hu⟩ := saturates_all he hD hne hconv diam bad (s:=1) (Or.inl rfl) hb ε hε
  simp only [one_mul] at hu
  have hF : D-ε+(p.2-b.2) < F e u (p.1-b.1) := by
    unfold L at hu; simp only [Prod.fst_sub,Prod.snd_sub] at hu; linarith
  obtain ⟨m,hm,v,hv⟩ := pad_gt he (p.1-b.1) u hF R
  have hdp := (N_le_iff he _ _).1 (diam p hp b hb)
  have hn : ‖p.1-b.1‖ ≤ 2*D := by simp only [Prod.fst_sub] at hdp; linarith [hdp.1]
  have hbig : (2*D)^2 < (R:ℝ)*(η/4)^2 := by
    dsimp [R,η]
    nlinarith [sq_pos_of_pos hD]
  obtain ⟨r,hr,hrsmall⟩ := small_rank he hm v (p.1-b.1) (η:=η/4) (M:=2*D)
    (by positivity) (by positivity) hn hbig
  have hlist : ∀ᶠ j in g, κ j ∉ range v :=
    hcof.eventually ((finite_range v).compl_mem_cofinite)
  have hold : ∀ᶠ j in g, |coord e ((a j).1-b.1) (v r)| < η/4 := by
    have B := (hweak (e (v r))).abs
    simpa [coord] using B.eventually (gt_mem_nhds (show |(0:ℝ)|<η/4 by simp; positivity))
  have hnew : ∀ᶠ j in g, |coord e (p.1-b.1) (κ j)| < η/8 := by
    have B := ((coord_cofinite he (p.1-b.1)).comp hcof).abs
    simpa using B.eventually (gt_mem_nhds (show |(0:ℝ)|<η/8 by simp; positivity))
  have hLzero : Tendsto (fun j => L e v (a j-b)) g (𝓝 0) := by
    have B := (weak_F_zero (e:=e) g (fun j => (a j).1-b.1) hweak (u:=v)).sub ht
    simpa [L] using B
  obtain ⟨j,hj,hjl,hjo,hjn,hjL⟩ :=
    (hκ.and (hlist.and (hold.and (hnew.and (hLzero.eventually (gt_mem_nhds hε)))))).exists
  have hoff : p.1-(a j).1 = (p.1-b.1)-((a j).1-b.1) := by abel
  have hOld : coord e (p.1-(a j).1) (v r) ≤ η/2 := by
    rw [hoff,coord_sub]
    linarith [(abs_lt.mp hrsmall).2,(abs_lt.mp hjo).1]
  have hNew : 7*η/8 ≤ coord e (p.1-(a j).1) (κ j) := by
    rw [hoff,coord_sub]
    linarith [(abs_lt.mp hjn).1]
  have hNear : D-3*ε < F e v (p.1-(a j).1)-(p.2-(a j).2) := by
    have H := L_sub (e:=e) v (p-b) (a j-b)
    rw [show p-b-(a j-b) = p-a j by abel] at H
    unfold L at H hjL
    simp only [Prod.fst_sub,Prod.snd_sub] at H hjL
    linarith
  have hsmall : 3*ε < weight R * η/4 := by dsimp [ε]; nlinarith [mul_pos (weight_pos R) hη]
  obtain ⟨vv,hvv⟩ := replace_gain v r hr.le (κ j) hjl (p.1-(a j).1)
    hη hsmall hOld hNew hNear
  have hdia := (N_le_iff he _ _).1 (diam p hp (a j) (w j).a.property)
  exact (not_lt_of_ge (hdia.2.2.1 m vv)) hvv
lemma strict_center (wc : WeakCompactness H) {A : Set (H × ℝ)} {D : ℝ} (hD : 0<D)
    (hne : A.Nonempty) (diam : ∀ a∈A,∀ b∈A,N e (a-b) ≤ D) :
    ∃ c : H × ℝ, ∃ r<D, ∀ a∈A,N e (a-c) ≤ r := by
  have H := not_bad_radius he wc (C:=Hull A) hD
    (hne.mono (fun _ hx => mem_Hull he hx)) (closed_Hull he A) (convex_Hull he A)
    (fun a ha b hb => Hull_diam he diam ha hb)
  unfold BadRadius at H
  push_neg at H
  obtain ⟨c,r,hr,h⟩ := H
  exact ⟨c,r,hr,fun a ha => h a (mem_Hull he ha)⟩
end MP
