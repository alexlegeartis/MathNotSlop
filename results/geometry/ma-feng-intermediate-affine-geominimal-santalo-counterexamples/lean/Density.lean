import Integration
noncomputable section
namespace MF
open MeasureTheory Set Filter
open scoped Topology BigOperators
variable {X : Type*}

def h (f : X→ℝ) : ℝ→X→ℝ := con 1+evar*liftF f
def hminus (f : X→ℝ) : ℝ→X→ℝ := con 1-evar*liftF f
def s (N k : ℕ) : ℝ := -(k:ℝ)*(N+2)/N
def v (N : ℕ) : ℝ := 4/((N+1:ℝ)*(N+3:ℝ))
def c1 (N k : ℕ) : ℝ := 2*(k:ℝ)/N
def c2 (N k : ℕ) : ℝ := 4*(k:ℝ)*(k-1:ℝ)/((N:ℝ)*(N-1:ℝ))
def b1 (N k : ℕ) : ℝ := (k:ℝ)*(k-1:ℝ)/2+2*(k:ℝ)*(k-1:ℝ)/N
def B (N k : ℕ) (f g : X→ℝ) : X→ℝ :=
  fun x => b1 N k * (f x)^2 + c2 N k*(g x-1)
def F (N k : ℕ) (f g : X→ℝ) : ℝ→X→ℝ :=
  (hminus f)^k - con (c1 N k)*evar*liftF f*(hminus f)^(k-1) +
  con (c2 N k)*evar^2*liftF (g-1)*(hminus f)^(k-2)

theorem v_pos (N : ℕ) : 0<v N := by unfold v; positivity

theorem h_jet {f : X→ℝ} (hf : NB (liftF f)) : Jet (h f) 1 f 0 := by
  refine ⟨NB.const 1,hf,NB.const 0,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hes x; simp [h,con,evar,liftF]

theorem hminus_jet {f : X→ℝ} (hf : NB (liftF f)) : Jet (hminus f) 1 (-f) 0 := by
  refine ⟨NB.const 1,hf.neg,NB.const 0,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hes x; simp [hminus,con,evar,liftF]; ring

theorem Jet.scale {F : ℝ→X→ℝ} {a b c : X→ℝ} (r : ℝ) (hF : Jet F a b c) :
    Jet (con r *F) (fun x=>r*a x) (fun x=>r*b x) (fun x=>r*c x) := by
  obtain ⟨R,hR,δ,hδ,hr⟩:=hF.rem
  refine ⟨(NB.const r).mul hF.ba,(NB.const r).mul hF.bb,(NB.const r).mul hF.bc,
    con r*R,(NB.const r).mul hR,δ,hδ,?_⟩
  intro e he hes x
  simp only [Pi.mul_apply,con]
  rw [hr e he hes x]
  ring

theorem hminus_pow_jet (tr : TaylorRpow) {f : X→ℝ} (hf : NB (liftF f)) (k : ℕ) :
    Jet ((hminus f)^k) 1 (fun x=>-(k:ℝ)*f x)
      (fun x=>(k:ℝ)*(k-1:ℝ)/2*(f x)^2) := by
  have hh:=(hminus_jet hf).rpow tr (k:ℝ)
  convert hh using 1
  · funext e x; simp [Real.rpow_natCast]
  · funext x; simp <;> ring
  · funext x; simp <;> ring

theorem evar_lift_jet {f : X→ℝ} (hf : NB (liftF f)) : Jet (evar*liftF f) 0 f 0 := by
  refine ⟨NB.const 0,hf,NB.const 0,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hes x; simp [evar,liftF]

theorem evar_sq_lift_jet {f : X→ℝ} (hf : NB (liftF f)) : Jet (evar^2*liftF f) 0 0 f := by
  refine ⟨NB.const 0,NB.const 0,hf,0,NB.const 0,1,by norm_num,?_⟩
  intro e he hes x; simp [evar,liftF]

theorem first_jet (tr : TaylorRpow) {f : X→ℝ} (hf : NB (liftF f)) (N k : ℕ) :
    Jet (con (c1 N k)*evar*liftF f*(hminus f)^(k-1)) 0
      (fun x=>c1 N k*f x) (fun x=> -c1 N k*((k-1:ℕ):ℝ)*(f x)^2) := by
  have hh:=((evar_lift_jet hf).mul (hminus_pow_jet tr hf (k-1))).scale (c1 N k)
  convert hh using 1
  · funext e x; simp [Pi.mul_apply,con]; ring
  · funext x; simp
  · funext x; simp
  · funext x; simp <;> ring

theorem second_jet (tr : TaylorRpow) {f g : X→ℝ} (hf : NB (liftF f)) (hg : NB (liftF g)) (N k : ℕ) :
    Jet (con (c2 N k)*evar^2*liftF (g-1)*(hminus f)^(k-2)) 0 0
      (fun x=>c2 N k*(g x-1)) := by
  have hg1 : NB (liftF (g-1)) := hg.sub (NB.const 1)
  have hh:=((evar_sq_lift_jet hg1).mul (hminus_pow_jet tr hf (k-2))).scale (c2 N k)
  convert hh using 1
  · funext e x; simp [Pi.mul_apply,con]; ring
  · funext x; simp
  · funext x; simp
  · funext x; simp

theorem F_jet (tr : TaylorRpow) {f g : X→ℝ} (hf : NB (liftF f)) (hg : NB (liftF g))
    (N k : ℕ) (hN : 0<N) (hk : 1≤k) :
    Jet (F N k f g) 1 (fun x=>s N k*f x) (B N k f g) := by
  have hh := ((hminus_pow_jet tr hf k).sub (first_jet tr hf N k)).add (second_jet tr hf hg N k)
  unfold F
  convert hh using 1
  · funext x; simp
  · funext x
    simp [s,c1]
    have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    field_simp
    <;> ring
  · funext x; simp [B,b1,c1,Nat.cast_sub hk]; ring

theorem F_zero (N : ℕ) (f g : X→ℝ) : F N 0 f g = 1 := by
  funext e x
  simp [F,c1,c2,con]

theorem F_zero_jet (N : ℕ) (f g : X→ℝ) :
    Jet (F N 0 f g) 1 (fun x=>s N 0*f x) (B N 0 f g) := by
  rw [F_zero]
  have hs : (fun x=>s N 0*f x) = 0 := by funext x; simp [s]
  have hb : B N 0 f g = 0 := by funext x; simp [B,b1,c2]
  rw [hs,hb]
  exact Jet.const 1

#print axioms MF.F_jet
#print axioms MF.F_zero_jet
