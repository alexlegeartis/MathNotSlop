import Taylor
import Phase
namespace Synge
noncomputable section
inductive Expr
  | const : ℂ → Expr
  | X : Expr
  | Y : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
def Expr.ev : Expr → ℂ → ℂ → ℂ
  | .const c,_,_ => c
  | .X,x,_ => x
  | .Y,_,y => y
  | .add p q,x,y => p.ev x y+q.ev x y
  | .mul p q,x,y => p.ev x y*q.ev x y
def E (j : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.I*z/(4:ℂ)^j)
def omega : ℂ := Complex.exp (Complex.I*((4*Real.pi/3:ℝ):ℂ))
def exprF (j : ℕ) (p : Expr) (x w : ℂ) : ℂ :=
  p.ev (x+w) (omega*E j w)
def ep (j : ℕ) (p : Expr) (z : ℂ) : ℂ := p.ev z (E j z)
def rational (j : ℕ) (p q : Expr) (z : ℂ) : ℂ := ep j p z/ep j q z
lemma ep_analytic (j : ℕ) (p : Expr) (z : ℂ) : AnalyticAt ℂ (ep j p) z := by
  induction p with
  | const _ => exact analyticAt_const
  | X => exact analyticAt_id
  | Y =>
    unfold ep Expr.ev E
    exact analyticAt_cexp.comp ((analyticAt_const.mul analyticAt_id).div_const)
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq
lemma expr_jets (j : ℕ) (p : Expr) : hasJets (exprF j p) := by
  induction p with
  | const c => exact jets_independent (f:=fun _ => c) analyticAt_const
  | X => exact jets_add jets_parameter (jets_independent analyticAt_id)
  | Y =>
    change hasJets (fun _ w => omega*E j w)
    apply jets_independent
    unfold E
    exact analyticAt_const.mul (analyticAt_cexp.comp ((analyticAt_const.mul analyticAt_id).div_const))
  | add p q hp hq => exact jets_add hp hq
  | mul p q hp hq => exact jets_mul hp hq
lemma expr_phase (j n : ℕ) (p : Expr) (w : ℂ) :
    ep j p (x (n+j)+w)=exprF j p (x (n+j)) w := by
  unfold ep exprF E omega
  rw [exp_phase]
end
end Synge
