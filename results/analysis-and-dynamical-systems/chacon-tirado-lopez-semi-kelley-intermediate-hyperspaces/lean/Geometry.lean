import Core
namespace Spiral
open Set TopologicalSpace
noncomputable section

def embed (s : Bool) (r : ℝ) (z : Circle) : P := (if s then 4-r else r,z)
def rad (s : Bool) (p : P) : ℝ := if s then 4-p.1 else p.1
@[simp] theorem rad_embed (s : Bool) (r : ℝ) (z : Circle) : rad s (embed s r z)=r := by
  cases s <;> simp [rad,embed]
@[simp] theorem snd_embed (s : Bool) (r : ℝ) (z : Circle) : (embed s r z).2=z := rfl
theorem rad_other (s : Bool) (p : P) : rad (!s) p=4-rad s p := by cases s <;> simp [rad]
theorem embed_rad (s : Bool) (p : P) : embed s (rad s p) p.2=p := by
  cases p with | mk r z => cases s <;> simp [embed,rad]
theorem embed_cont (s : Bool) : Continuous (fun p : P => embed s p.1 p.2) := by
  cases s <;> unfold embed <;> simp <;> constructor <;> fun_prop
theorem rad_cont (s : Bool) : Continuous (rad s) := by
  cases s <;> unfold rad <;> simp <;> fun_prop
theorem rad_dist (s : Bool) (p q : P) : |rad s p-rad s q|≤dist p q := by
  rw [Prod.dist_eq]
  cases s
  · exact le_max_left _ _
  · simp only [rad,if_true]
    rw [show 4-p.1-(4-q.1)=-(p.1-q.1) by ring,abs_neg]
    exact le_max_left _ _
theorem same_angle_dist (s : Bool) {p q : P} (h : p.2=q.2) :
    dist p q=|rad s p-rad s q| := by
  rw [Prod.dist_eq,h,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
  cases s
  · rfl
  · simp only [rad,if_true]
    rw [show 4-p.1-(4-q.1)=-(p.1-q.1) by ring,abs_neg]

def radiusOffset (u : ℝ) : ℝ := c/max 1 u
theorem offset_pos (u : ℝ) : 0<radiusOffset u := by unfold radiusOffset; positivity [c_pos, le_max_left (1:ℝ) u]
theorem offset_le (u : ℝ) : radiusOffset u≤c := by
  unfold radiusOffset
  exact (div_le_iff₀ (by linarith [le_max_left (1:ℝ) u])).mpr (by nlinarith [c_pos,le_max_left (1:ℝ) u])
theorem offset_of_ge {u : ℝ} (h : 1≤u) : radiusOffset u=c/u := by simp [radiusOffset,max_eq_right h]
theorem offset_mono {u v : ℝ} (h : u≤v) : radiusOffset v≤radiusOffset u :=
  div_le_div_of_nonneg_left c_pos.le (by linarith [le_max_left (1:ℝ) u]) (max_le_max le_rfl h)
theorem offset_cont : Continuous radiusOffset := by
  unfold radiusOffset
  exact continuous_const.div (continuous_const.max continuous_id) (fun x => ne_of_gt (by linarith [le_max_left (1:ℝ) x]))

def circleCurve (s : Bool) (r : ℝ) (u : ℝ) : P := embed s r (ang u)
def outCurve (s : Bool) (u : ℝ) : P := embed s (1+radiusOffset u) (ang u)
def inCurve (s : Bool) (u : ℝ) : P := embed s (1-radiusOffset u) (ang u)
def bridge (u : ℝ) : P := (3-c+(2*c-2)*u,ang u)

theorem circle_cont (s : Bool) (r : ℝ) : Continuous (circleCurve s r) :=
  (embed_cont s).comp (continuous_const.prodMk ang_cont)
theorem out_cont (s : Bool) : Continuous (outCurve s) :=
  (embed_cont s).comp ((continuous_const.add offset_cont).prodMk ang_cont)
theorem in_cont (s : Bool) : Continuous (inCurve s) :=
  (embed_cont s).comp ((continuous_const.sub offset_cont).prodMk ang_cont)
theorem bridge_cont : Continuous bridge :=
  (by fun_prop : Continuous (fun u : ℝ => 3-c+(2*c-2)*u)).prodMk ang_cont

def baseSide (s : Bool) : Set P :=
  {p | rad s p=1 ∨ (∃ m : ℕ, rad s p=1+radiusOffset (m+1)) ∨
    (∃ u≥1, outCurve s u=p) ∨ (∃ u≥1, inCurve s u=p)}
def X : Set P := baseSide false ∪ baseSide true ∪ bridge '' Icc 0 1

theorem side_subset_X (s : Bool) : baseSide s⊆X := by
  cases s
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left

theorem base_bounds {s : Bool} {p : P} (hp : p∈baseSide s) :
    1-c≤rad s p ∧ rad s p≤1+c := by
  rcases hp with h|⟨m,h⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · constructor <;> linarith [c_pos]
  · constructor <;> linarith [offset_pos (m+1),offset_le (m+1)]
  · simp only [outCurve,rad_embed]
    constructor <;> linarith [offset_pos u,offset_le u]
  · simp only [inCurve,rad_embed]
    constructor <;> linarith [offset_pos u,offset_le u]

theorem bridge_bounds {u : ℝ} (hu : u∈Icc 0 1) (s : Bool) :
    1+c≤rad s (bridge u) ∧ rad s (bridge u)≤3-c := by
  cases s <;> simp [rad,bridge] <;> constructor <;> nlinarith [c_lt,hu.1,hu.2]

theorem opposite_bounds {s : Bool} {p : P} (hp : p∈baseSide (!s)) :
    3-c≤rad s p ∧ rad s p≤3+c := by
  have H := base_bounds hp
  rw [rad_other] at H
  constructor <;> linarith [H.1,H.2]

theorem inner_only {s : Bool} {p : P} (hp : p∈X) (hr : rad s p<1) :
    ∃ u≥1, inCurve s u=p := by
  have H : p∈baseSide s ∨ p∈baseSide (!s) ∨ p∈bridge '' Icc 0 1 := by
    cases s <;> simpa [X,or_assoc,or_left_comm,or_comm] using hp
  rcases H with hp|hp|⟨u,hu,rfl⟩
  · rcases hp with h|⟨m,h⟩|⟨u,hu,rfl⟩|hi
    · linarith
    · linarith [offset_pos (m+1)]
    · simp [outCurve] at hr
      linarith [offset_pos u]
    · exact hi
  · linarith [(opposite_bounds hp).1,c_lt]
  · linarith [(bridge_bounds hu s).1,c_pos]

theorem circle_in_X (s : Bool) (u : ℝ) : circleCurve s 1 u∈X :=
  side_subset_X s (Or.inl (rad_embed _ _ _))
theorem ring_in_X (s : Bool) (m : ℕ) (u : ℝ) :
    circleCurve s (1+radiusOffset (m+1)) u∈X :=
  side_subset_X s (Or.inr (Or.inl ⟨m,rad_embed _ _ _⟩))
theorem out_in_X (s : Bool) {u : ℝ} (hu : 1≤u) : outCurve s u∈X :=
  side_subset_X s (Or.inr (Or.inr (Or.inl ⟨u,hu,rfl⟩)))
theorem in_in_X (s : Bool) {u : ℝ} (hu : 1≤u) : inCurve s u∈X :=
  side_subset_X s (Or.inr (Or.inr (Or.inr ⟨u,hu,rfl⟩)))

def ringF (s : Bool) (m : ℕ) := circleCurve s (1+radiusOffset (m+1))
def outTurn (s : Bool) (m : ℕ) (u : ℝ) : P := outCurve s (u+(m+1))
def inTurn (s : Bool) (m : ℕ) (u : ℝ) : P := inCurve s (u+(m+1))
theorem ringF_cont (s : Bool) (m : ℕ) : Continuous (ringF s m) := circle_cont _ _
theorem outTurn_cont (s : Bool) (m : ℕ) : Continuous (outTurn s m) :=
  (out_cont s).comp (by fun_prop)
theorem inTurn_cont (s : Bool) (m : ℕ) : Continuous (inTurn s m) :=
  (in_cont s).comp (by fun_prop)
@[simp] theorem angle_circle (s : Bool) (r u : ℝ) : (circleCurve s r u).2=ang u := rfl
@[simp] theorem angle_ring (s : Bool) (m : ℕ) (u : ℝ) : (ringF s m u).2=ang u := rfl
@[simp] theorem angle_outTurn (s : Bool) (m : ℕ) (u : ℝ) : (outTurn s m u).2=ang u := by
  unfold outTurn outCurve
  simpa only [snd_embed,Nat.cast_add,Nat.cast_one] using ang_add_nat u (m+1)
@[simp] theorem angle_inTurn (s : Bool) (m : ℕ) (u : ℝ) : (inTurn s m u).2=ang u := by
  unfold inTurn inCurve
  simpa only [snd_embed,Nat.cast_add,Nat.cast_one] using ang_add_nat u (m+1)

theorem link_start (s : Bool) (m : ℕ) : ringF s m 0=outTurn s m 0 := by
  unfold ringF circleCurve outTurn outCurve
  congr 1
  · simp
  · symm; simpa only [zero_add,Nat.cast_add,Nat.cast_one] using ang_add_nat 0 (m+1)
theorem link_end (s : Bool) (m : ℕ) : outTurn s m 1=ringF s (m+1) 1 := by
  unfold ringF circleCurve outTurn outCurve
  congr 1
  · congr 2 <;> push_cast <;> ring
  · simpa only [Nat.cast_add,Nat.cast_one] using ang_add_nat 1 (m+1)
theorem bridge_start : bridge 0=ringF true 0 0 := by
  unfold bridge ringF circleCurve embed
  simp [radiusOffset]
  ring
theorem bridge_end : bridge 1=ringF false 0 0 := by
  unfold bridge ringF circleCurve embed
  have H : ang 1=ang 0 := by simpa using ang_add_nat 0 1
  simp [radiusOffset,H]
  ring

def MArc (s : Bool) (a : ℝ) : H := segment (circleCurve s 1) (circle_cont s 1) a (a+ell)
def AArc (s : Bool) (m : ℕ) (a : ℝ) : H := segment (ringF s m) (ringF_cont s m) a (a+ell)
def BArc (s : Bool) (m : ℕ) (a : ℝ) : H := segment (outTurn s m) (outTurn_cont s m) a (a+ell)
def IArc (s : Bool) (m : ℕ) (a : ℝ) : H := segment (inTurn s m) (inTurn_cont s m) a (a+ell)
theorem M_cont (s : Bool) : Continuous (MArc s) :=
  (segment_cont _ _).comp (show Continuous (fun a:ℝ => (a,a+ell)) by fun_prop)
theorem A_cont (s : Bool) (m : ℕ) : Continuous (AArc s m) :=
  (segment_cont _ _).comp (show Continuous (fun a:ℝ => (a,a+ell)) by fun_prop)
theorem B_cont (s : Bool) (m : ℕ) : Continuous (BArc s m) :=
  (segment_cont _ _).comp (show Continuous (fun a:ℝ => (a,a+ell)) by fun_prop)
theorem I_cont (s : Bool) (m : ℕ) : Continuous (IArc s m) :=
  (segment_cont _ _).comp (show Continuous (fun a:ℝ => (a,a+ell)) by fun_prop)

def Cset : Set H := {A | IsConnected (A:Set P) ∧ (A:Set P)⊆X}
def Fullset : Set H := {A | (A:Set P)⊆X}

theorem segment_in_C {f : ℝ→P} {hf : Continuous f} {a b : ℝ}
    (H : ∀ u∈Icc (0:ℝ) 1, f (a+(b-a)*u)∈X) :
    segment f hf a b∈Cset := by
  refine ⟨segment_connected _ _ _ _,?_⟩
  intro p hp
  obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  exact H u hu

theorem M_in_C (s : Bool) (a : ℝ) : MArc s a∈Cset :=
  segment_in_C fun _ _ => circle_in_X _ _
theorem A_in_C (s : Bool) (m : ℕ) (a : ℝ) : AArc s m a∈Cset :=
  segment_in_C fun _ _ => ring_in_X _ _ _
theorem B_in_C (s : Bool) (m : ℕ) {a : ℝ} (ha : 0≤a) : BArc s m a∈Cset := by
  apply segment_in_C
  intro u hu
  apply out_in_X
  change 1≤a+(a+ell-a)*u+(m+1)
  have hm : 0≤(m:ℝ) := by positivity
  unfold ell
  nlinarith [hu.1]
theorem I_in_C (s : Bool) (m : ℕ) {a : ℝ} (ha : 0≤a) : IArc s m a∈Cset := by
  apply segment_in_C
  intro u hu
  apply in_in_X
  change 1≤a+(a+ell-a)*u+(m+1)
  have hm : 0≤(m:ℝ) := by positivity
  unfold ell
  nlinarith [hu.1]

theorem angular_seg {f : ℝ→P} {hf : Continuous f} (H : ∀ u, (f u).2=ang u) (a b : ℝ) :
    angleImage (segment f hf a b)=segment ang ang_cont a b := by
  apply NonemptyCompacts.ext
  ext z
  change z∈angleImage (segment f hf a b) ↔ z∈segment ang ang_cont a b
  rw [angleImage_mem,segment_mem]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
    exact ⟨u,hu,(H _).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨f (a+(b-a)*u),(segment_mem _ _ _ _ _).mpr ⟨u,hu,rfl⟩,H _⟩
theorem M_angle (s : Bool) (a : ℝ) : angleImage (MArc s a)=circularArc a := angular_seg (by simp) _ _
theorem A_angle (s : Bool) (m : ℕ) (a : ℝ) : angleImage (AArc s m a)=circularArc a := angular_seg (by simp) _ _
theorem B_angle (s : Bool) (m : ℕ) (a : ℝ) : angleImage (BArc s m a)=circularArc a := angular_seg (by simp) _ _
theorem I_angle (s : Bool) (m : ℕ) (a : ℝ) : angleImage (IArc s m a)=circularArc a := angular_seg (by simp) _ _

theorem M_rad {s : Bool} {a : ℝ} {p : P} (hp : p∈MArc s a) : rad s p=1 := by
  obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  exact rad_embed _ _ _
theorem A_rad {s : Bool} {m : ℕ} {a : ℝ} {p : P} (hp : p∈AArc s m a) : rad s p=1+radiusOffset (m+1) := by
  obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  exact rad_embed _ _ _
theorem B_rad {s : Bool} {m : ℕ} {a : ℝ} {p : P} (ha : 0≤a) (hp : p∈BArc s m a) :
    1≤rad s p ∧ rad s p≤1+radiusOffset (m+1) := by
  obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  simp only [outTurn,outCurve,rad_embed]
  have h : (m+1:ℝ)≤a+(a+ell-a)*u+(m+1) := by
    unfold ell
    nlinarith [hu.1]
  constructor <;> linarith [offset_pos (a+(a+ell-a)*u+(m+1)),offset_mono h]

theorem sameAngle_near_M {s : Bool} {a e : ℝ} {A : H} (he : 0≤e)
    (hangle : angleImage A=circularArc a) (hrad : ∀ p∈A, |rad s p-1|≤e) :
    dist A (MArc s a)≤e := by
  apply nc_dist_le he
  · intro p hp
    have H : p.2∈angleImage A := (angleImage_mem _ _).mpr ⟨p,hp,rfl⟩
    rw [hangle,← M_angle s a] at H
    obtain ⟨q,hq,h⟩ := (angleImage_mem _ _).mp H
    exact ⟨q,hq,by rw [same_angle_dist s h.symm,M_rad hq]; exact hrad p hp⟩
  · intro q hq
    have H : q.2∈angleImage (MArc s a) := (angleImage_mem _ _).mpr ⟨q,hq,rfl⟩
    rw [M_angle s a,←hangle] at H
    obtain ⟨p,hp,h⟩ := (angleImage_mem _ _).mp H
    exact ⟨p,hp,by rw [dist_comm,same_angle_dist s h,M_rad hq]; exact hrad p hp⟩

#print axioms inner_only
#print axioms sameAngle_near_M
end
end Spiral
