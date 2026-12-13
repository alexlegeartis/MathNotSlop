import LabelledEndpoint
open Set
namespace Alexander

def mix (t : ℝ) (u v : Plane) : Plane :=
  ((1-t)*u.1+t*v.1,(1-t)*u.2+t*v.2)

def mixSet (t : ℝ) (S T : Set Plane) : Set Plane :=
  {z | ∃ u∈S, ∃ v∈T, mix t u v = z}

/-- Minkowski linearity of planar convex perimeter, written only for
bounded convex sets; the disk intersections are proved convex below. -/
def PerimeterMix (per : Set Plane → ℝ) : Prop :=
  ∀ (S T : Set Plane) (t : ℝ), S.Nonempty → T.Nonempty → Convex ℝ S → Convex ℝ T →
    (∃ q r, S⊆disk q r) → (∃ q r, T⊆disk q r) → 0≤t → t≤1 →
    per (mixSet t S T)=(1-t)*per S+t*per T

theorem mix_distSq_le {t : ℝ} (ht : 0≤t) (ht' : t≤1) (u v x y : Plane) :
    distSq (mix t u v) (mix t x y) ≤ (1-t)*distSq u x+t*distSq v y := by
  simp only [mix,distSq]
  have H := mul_nonneg (mul_nonneg (sub_nonneg.2 ht') ht)
    (add_nonneg (sq_nonneg ((u.1-x.1)-(v.1-y.1))) (sq_nonneg ((u.2-x.2)-(v.2-y.2))))
  nlinarith only [H]

theorem mix_diag (t : ℝ) (u : Plane) : mix t u u=u := by
  apply Prod.ext <;> simp only [mix] <;> ring

theorem disk_convex' (w : Plane) (r : ℝ) : Convex ℝ (disk w r) := by
  intro x hx y hy a b ha hb hab
  have H : a • x+b • y = mix b x y := by
    have H₀ : a=1-b := by linarith
    subst a
    rfl
  rw [H]
  have hb₁ : b≤1 := by linarith
  have J := mix_distSq_le hb hb₁ x y w w
  rw [mix_diag] at J
  exact J.trans (by
    have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hb₁)
    have B := mul_le_mul_of_nonneg_left hy hb
    nlinarith only [A,B])

theorem unitMeet_convex (S : Set Plane) : Convex ℝ (unitMeet S) := by
  intro x hx y hy a b ha hb hab z hz
  have hsym (u v : Plane) : distSq u v = distSq v u := by unfold distSq; ring
  change distSq z _ ≤ 1^2
  rw [hsym]
  exact disk_convex' z 1 (show x∈disk z 1 by change distSq x z≤1^2; rw [hsym]; exact hx hz)
     (show y∈disk z 1 by change distSq y z≤1^2; rw [hsym]; exact hy hz) ha hb hab

theorem unitMeet_bound {S : Set Plane} (hs : S.Nonempty) :
    ∃ q r, unitMeet S ⊆ disk q r := by
  obtain ⟨q,hq⟩ := hs
  refine ⟨q,1,fun v hv => ?_⟩
  have h : distSq q v ≤ 1^2 := hv hq
  change distSq v q ≤ 1^2
  convert h using 1 <;> unfold distSq <;> ring

theorem labelled_hull_convex {ι : Type} [Fintype ι] [Nonempty ι]
    (per : Set Plane → ℝ) (dual : DualRule per) (pm : PerimeterMix per)
    (mono : BoundedPerimeterMono per) (x y : ι → Plane) (t : ℝ)
    (ht : 0≤t) (ht' : t≤1)
    (hx : (unitMeet (range x)).Nonempty) (hy : (unitMeet (range y)).Nonempty) :
    per (ballHull (range (fun i => mix t (x i) (y i)))) ≤
      (1-t)*per (ballHull (range x))+t*per (ballHull (range y)) := by
  let z := fun i => mix t (x i) (y i)
  have incl : mixSet t (unitMeet (range x)) (unitMeet (range y)) ⊆ unitMeet (range z) := by
    rintro _ ⟨u,hu,v,hv,rfl⟩ _ ⟨i,rfl⟩
    have H := mix_distSq_le ht ht' (x i) (y i) u v
    exact H.trans (by
      have A := mul_le_mul_of_nonneg_left (hu (mem_range_self i)) (sub_nonneg.2 ht')
      have B := mul_le_mul_of_nonneg_left (hv (mem_range_self i)) ht
      nlinarith only [A,B])
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have mx : (unitMeet (range x)).Nonempty := ⟨u,hu⟩
  have my : (unitMeet (range y)).Nonempty := ⟨v,hv⟩
  have mz : (unitMeet (range z)).Nonempty := ⟨_,incl ⟨u,hu,v,hv,rfl⟩⟩
  obtain ⟨q,r,hqr⟩ := unitMeet_bound (range_nonempty z)
  have H := mono _ _ _ _ hqr incl
  rw [pm _ _ t mx my (unitMeet_convex _) (unitMeet_convex _) (unitMeet_bound (range_nonempty x)) (unitMeet_bound (range_nonempty y)) ht ht'] at H
  have Dx := dual _ (Set.finite_range x) (range_nonempty x) mx
  have Dy := dual _ (Set.finite_range y) (range_nonempty y) my
  have Dz := dual _ (Set.finite_range z) (range_nonempty z) mz
  change per (ballHull (range z)) ≤ _
  nlinarith only [H,Dz, congrArg (fun x : ℝ => (1-t)*x) Dx, congrArg (fun x : ℝ => t*x) Dy]

noncomputable def polar (R θ : ℝ) : Plane := (R*Real.cos θ,R*Real.sin θ)

noncomputable def angleWindow (k : ℝ) : Set ℝ :=
  Icc (-Real.arcsin k) (Real.pi+Real.arcsin k)

theorem chord_push {R k : ℝ} (hR : 0<R) (hk : 0≤k) (hk₁ : k≤1)
    (x : Plane) (hx : x∈cap R (k*R)) :
    ∃ a b t : ℝ, a∈angleWindow k ∧ b∈angleWindow k ∧ 0≤t ∧ t≤1 ∧
      polar R a∈cap R (k*R) ∧ polar R b∈cap R (k*R) ∧ mix t (polar R a) (polar R b)=x := by
  obtain ⟨hd,hy⟩ := hx
  change distSq x (0,0)≤R^2 at hd
  simp only [distSq,sub_zero] at hd
  have Hx : |x.2|≤R := (sq_le_sq₀ (abs_nonneg _) hR.le).1 (by rw [sq_abs]; nlinarith [sq_nonneg x.1])
  have Hy : -(k*R)≤x.2 := hy
  let θ := Real.arcsin (x.2/R)
  have thetaSin : Real.sin θ=x.2/R := Real.sin_arcsin (by rw [le_div_iff₀ hR]; linarith [(abs_le.mp Hx).1])
     (by rw [div_le_iff₀ hR]; linarith [(abs_le.mp Hx).2])
  have thetaLo : -Real.arcsin k ≤ θ := by
    rw [← Real.arcsin_neg]
    exact Real.monotone_arcsin (by rw [le_div_iff₀ hR]; linarith)
  have thetaHi : θ≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have K : 0≤Real.arcsin k := Real.arcsin_nonneg.2 hk
  let A := polar R θ
  let B := polar R (Real.pi-θ)
  let d := R*Real.cos θ
  have d₀ : 0≤d := mul_nonneg hR.le (Real.cos_arcsin_nonneg _)
  have Aeq : A=(d,x.2) := by
    simp [A,polar,d,thetaSin]
    field_simp
  have Beq : B=(-d,x.2) := by
    simp [B,polar,d,Real.cos_pi_sub,Real.sin_pi_sub,thetaSin]
    field_simp
  have dsq : d^2+x.2^2=R^2 := by
    have H := congrArg (fun z : ℝ => R^2*z) (Real.sin_sq_add_cos_sq θ)
    have J : R*Real.sin θ=x.2 := congrArg Prod.snd Aeq
    unfold d
    linear_combination H + (x.2+R*Real.sin θ)*(Eq.symm J)
  have hAx : A∈cap R (k*R) := by
    rw [Aeq]
    exact ⟨by change distSq (d,x.2) (0,0)≤R^2; simpa [distSq] using dsq.le,Hy⟩
  have hBx : B∈cap R (k*R) := by
    rw [Beq]
    exact ⟨by change distSq (-d,x.2) (0,0)≤R^2; simpa [distSq] using dsq.le,Hy⟩
  have hxx : |x.1|≤d := (sq_le_sq₀ (abs_nonneg _) d₀).1 (by rw [sq_abs]; linarith)
  have hθ : θ∈angleWindow k := ⟨thetaLo,by linarith [Real.pi_pos]⟩
  have hϕ : Real.pi-θ∈angleWindow k := ⟨by linarith [Real.pi_pos],by linarith⟩
  by_cases Hd : d=0
  · have H0 : x.1=0 := by linarith [(abs_le.mp hxx).1,(abs_le.mp hxx).2]
    refine ⟨θ,Real.pi-θ,0,hθ,hϕ,le_rfl,by norm_num,hAx,hBx,?_⟩
    change mix 0 A B=x
    rw [Aeq,Beq,Hd]
    apply Prod.ext <;> simp [mix,H0]
  · have hdpos : 0<d := lt_of_le_of_ne d₀ (Ne.symm Hd)
    let t := (d-x.1)/(2*d)
    have hden : 0<2*d := by positivity
    refine ⟨θ,Real.pi-θ,t,hθ,hϕ,div_nonneg (by linarith [(abs_le.mp hxx).2]) hden.le,?_,hAx,hBx,?_⟩
    · exact (div_le_iff₀ hden).2 (by linarith [(abs_le.mp hxx).1])
    · change mix t A B=x
      rw [Aeq,Beq]
      apply Prod.ext
      · simp only [mix,t]
        field_simp [Hd]
        ring
      · simp only [mix]
        ring

theorem push_finite_to_arc {ι : Type} [Fintype ι] [Nonempty ι]
    (per : Set Plane → ℝ) (dual : DualRule per) (pm : PerimeterMix per)
    (mono : BoundedPerimeterMono per) {R k : ℝ} (hR : 0<R) (hR₁ : R≤1)
    (hk : 0≤k) (hk₁ : k≤1) (x : ι → Plane) (hx : ∀ i, x i∈cap R (k*R)) :
    ∃ θ : ι → ℝ, (∀ i, θ i∈angleWindow k) ∧ per (ballHull (range x))≤
      per (ballHull (range (polar R∘θ))) := by
  classical
  let A := polar R '' angleWindow k
  have H (s : Finset ι) :
      ∃ y : ι → Plane, (∀ i, y i∈cap R (k*R)) ∧ (∀ i∈s,y i∈A) ∧
        per (ballHull (range x)) ≤ per (ballHull (range y)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,by simp,le_rfl⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy,hy',hxy⟩ := ih
      obtain ⟨a,b,t,ha,hb,ht,ht',hpa,hpb,hm⟩ := chord_push hR hk hk₁ (y i) (hy i)
      let ua := Function.update y i (polar R a)
      let ub := Function.update y i (polar R b)
      have cap_update (z : Plane) (hz : z∈cap R (k*R)) (j : ι) :
          Function.update y i z j ∈ cap R (k*R) := by
        by_cases H : j=i
        · subst j; simpa using hz
        · simpa [Function.update_of_ne H] using hy j
      have hA := cap_update (polar R a) hpa
      have hB := cap_update (polar R b) hpb
      have C : (fun j => mix t (ua j) (ub j))=y := by
        funext j
        by_cases H : j=i
        · subst j; simpa [ua,ub] using hm
        · simp [ua,ub,Function.update_of_ne H,mix_diag]
      have m (u : ι → Plane) (hu : ∀ i, u i∈cap R (k*R)) : (unitMeet (range u)).Nonempty :=
        unitMeet_of_subset_disk hR.le hR₁ (by rintro _ ⟨j,rfl⟩; exact (hu j).1)
      have Q := labelled_hull_convex per dual pm mono ua ub t ht ht' (m ua hA) (m ub hB)
      rw [C] at Q
      have choice (z : Plane) (hz : z∈A) (hzc : z∈cap R (k*R))
          (hzle : per (ballHull (range y)) ≤ per (ballHull (range (Function.update y i z)))) :
          ∃ w : ι → Plane, (∀ j, w j∈cap R (k*R)) ∧ (∀ j∈insert i s,w j∈A) ∧
            per (ballHull (range x))≤per (ballHull (range w)) := by
        refine ⟨Function.update y i z,cap_update z hzc,?_,hxy.trans hzle⟩
        intro j hj
        by_cases H : j=i
        · subst j; simpa using hz
        · rw [Function.update_of_ne H]
          exact hy' j ((Finset.mem_insert.1 hj).resolve_left H)
      by_cases W : per (ballHull (range ua))≤per (ballHull (range ub))
      · apply choice (polar R b) ⟨b,hb,rfl⟩ hpb
        have J := mul_le_mul_of_nonneg_left W (sub_nonneg.2 ht')
        dsimp [ua,ub] at Q J
        nlinarith only [Q,J]
      · apply choice (polar R a) ⟨a,ha,rfl⟩ hpa
        have J := mul_le_mul_of_nonneg_left (le_of_not_ge W) ht
        dsimp [ua,ub] at Q J
        nlinarith only [Q,J]
  obtain ⟨y,_,hy,hxy⟩ := H Finset.univ
  have hh (i : ι) : ∃ t∈angleWindow k, polar R t=y i := hy i (Finset.mem_univ _)
  choose θ hθ hθ' using hh
  exact ⟨θ,hθ,by simpa only [show polar R∘θ=y from funext hθ'] using hxy⟩

#print axioms labelled_hull_convex
#print axioms chord_push
#print axioms push_finite_to_arc
end Alexander
