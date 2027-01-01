import BackCore
import ContactRec
namespace DK
open Set MeasureTheory
open scoped Classical
lemma D_step (p : Params) (t j : ℕ) (hj : 0<j) :
 D p (t+1) j=u p*D p t (j+1)+v p*D p t (j-1)+w p*D p t j := by
 let X : Omega→Env×Env := fun ω=>((ω 0 (-1)).1,(ω 0 ((j:ℤ)-1)).1)
 let E : Env×Env→Set Omega := fun ab =>
   BE 1 t (Icc (0-hasR ab.1) ((j:ℤ)-1-1+hasL ab.2))
 have hj' : (-1:ℤ)≠(j:ℤ)-1 := by omega
 have hEq : D p (t+1) j=P p {ω|ω∈E (X ω)} := by
   unfold D
   congr 1
   ext ω
   change (back (env ω) alive 0 (Icc 0 ((j:ℤ)-1)) (t+1)).Nonempty ↔ _
   rw [Nat.add_comm t 1,back_add,show back (env ω) alive 0 (Icc 0 ((j:ℤ)-1)) 1 =
       pred (env ω) alive 0 (Icc 0 ((j:ℤ)-1)) by rfl,
       pred_interval _ _ (by omega : 0 ≤ (j:ℤ)-1)]
   simp [BE,E,X,env]
 have he (e : Env×Env) : MeasurableSet (E e) := BE_meas _ _ _
 have hde (e : Env×Env) : depends (Finset.Ico 1 (1+t)) (fun ω=>decide (ω∈E e)) := BE_dep _ _ _
 rw [hEq,P_cases p 1 t X Finset.univ (by fun_prop)
    (by intro ω ψ h; unfold X; rw [h 0 (by simp)]) (by simp) E he hde]
 have hm (ab : Env×Env) : P p {ω|X ω=ab}=ew p ab.1*ew p ab.2 := by
   rcases ab with ⟨e,f⟩
   simp only [X,Prod.mk.injEq]
   have h := P_two_cells p 0 hj' {c:Cell|c.1=e} {c:Cell|c.1=f} (cell_exists_meas _) (cell_exists_meas _)
   rw [cell_env,cell_env] at h
   exact h
 have step (ab : Env×Env) : P p (E ab) = D p t
    (((j:ℤ)-1+hasL ab.2+hasR ab.1).toNat) := by
   unfold E
   have hr : 0 ≤ hasR ab.1 := by unfold hasR; split <;> omega
   have hl : 0 ≤ hasL ab.2 := by unfold hasL; split <;> omega
   rw [← D_shift p 1 t (0-hasR ab.1)]
   congr 3
   omega
 simp only [hm,step,Fintype.sum_prod_type,sum_env,ew]
 have a0 : ((j:ℤ)-1+0+0).toNat=j-1 := by omega
 have a1 : ((j:ℤ)-1+1+0).toNat=j := by omega
 have a2 : ((j:ℤ)-1+0+1).toNat=j := by omega
 have a3 : ((j:ℤ)-1+1+1).toNat=j+1 := by omega
 simp only [hasR,hasL,reduceCtorEq,if_false,if_true,a0,a1,a2,a3]
 unfold u v w a
 ring

lemma translates_interval {a b l r : ℤ} (hab : a≤b) (hlr : l≤r) :
 {y : ℤ | ∃ x ∈ Icc a b, x-y ∈ Icc l r} = Icc (a-r) (b-l) := by
 ext y
 simp only [mem_setOf_eq,mem_Icc]
 constructor
 · rintro ⟨x,⟨_,_⟩,_,_⟩; omega
 · intro h
   exact ⟨max a (l+y), by omega, by omega⟩
lemma translates_card {a b l r : ℤ} (hab : a≤b) (hlr : l≤r) :
    (Finset.Icc (a-r) (b-l)).card = (b-a).toNat + (r-l+1).toNat := by
  rw [Int.card_Icc]
  omega
end DK
