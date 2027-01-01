import ContactRec
import Reverse
namespace DK
open Set MeasureTheory
open scoped Classical
def accepts (S : Set ℤ) (x : ℤ) (c : Cell) : Prop :=
 c.2=true ∧ ∃ b : Bool, allow c.1 b ∧ go x b ∈ S
noncomputable def rate (p : Params) (S : Set ℤ) (x : ℤ) : ℝ :=
 if x∈S ∧ x+1∈S then 1-p.ε
 else if x∈S ∨ x+1∈S then (1-p.ε)*(1+p.d)/2 else 0
lemma step_site (p : Params) (S : Set ℤ) (x : ℤ) (s : ℕ) :
    P p {ω | x ∈ pred (env ω) (keep ω) s S} = rate p S x := by
 let X : Omega → Cell := fun ω => ω s x
 let E : Cell → Set Omega := fun c => if accepts S x c then univ else ∅
 have he (c : Cell) : MeasurableSet (E c) := by
   unfold E; split <;> simp
 have hd (c : Cell) : depends (Finset.Ico (s+1) (s+1+0)) (fun ω=>decide (ω∈E c)) := by
   intro ω ψ h
   unfold E; split <;> simp
 have eq : {ω | x ∈ pred (env ω) (keep ω) s S} = {ω | ω ∈ E (X ω)} := by
   ext ω
   change accepts S x (X ω) ↔ ω ∈ E (X ω)
   by_cases h : accepts S x (X ω) <;> simp [E,h]
 have hm (c : Cell) : P p {ω|X ω=c}=ew p c.1 * (if c.2 then 1-p.ε else p.ε) := by
   change P p ((fun ω : Omega=>ω s x) ⁻¹' {c}) = _
   rw [P_one_cell p s x _ (measurableSet_singleton _)]
   rcases c with ⟨e,b⟩; exact cell_joint p e b
 rw [eq,P_cases p (s+1) 0 X Finset.univ (by fun_prop)
   (by intro ω ψ h; exact congrFun (h s (by simp)) x) (by simp) E he hd]
 simp only [hm,Fintype.sum_prod_type,sum_env,Fintype.sum_bool]
 by_cases h : x ∈ S <;> by_cases k : x+1 ∈ S <;>
   simp [rate,E,accepts,Bool.exists_bool,allow,go,h,k,P_univ,P_empty,ew] <;> ring

lemma lower_transfer (σ : ℝ → ℝ) (q z : ℝ) (hz : z≤q)
    (mono : MonotoneOn σ (Icc 0 q)) (extinct : σ z = 0)
    (ne : {x : ℝ | x ∈ Icc 0 q ∧ 0 < σ x}.Nonempty) :
    z ≤ sInf {x : ℝ | x ∈ Icc 0 q ∧ 0 < σ x} := by
  apply le_csInf ne
  rintro x ⟨hx,hp⟩
  by_contra! h
  have k := mono (show x ∈ Icc 0 q from ⟨hx.1,h.le.trans hz⟩)
    (show z ∈ Icc 0 q from ⟨hx.1.trans h.le,hz⟩) h.le
  linarith
end DK
