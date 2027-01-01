import Model
import Mathlib.Algebra.BigOperators.Intervals
open Matrix Finset
open scoped Matrix BigOperators
namespace Tridiag
noncomputable section

def lower (N:ℕ) (a b:ℕ→ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>if i=j then 1 else if i.val=j.val+1 then -b i.val/pivot a b j.val else 0
def upper (N:ℕ) (a b:ℕ→ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>if i=j then pivot a b i.val else if j.val=i.val+1 then -a i.val else 0

def uChain (a b:ℕ→ℝ) (i j:ℕ) : ℝ := ∏ s∈Ico i j,a s/pivot a b s
def lChain (a b:ℕ→ℝ) (i j:ℕ) : ℝ := ∏ s∈Ico i j,b (s+1)/pivot a b s

def uInv (N:ℕ) (a b:ℕ→ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>if i.val ≤ j.val then uChain a b i.val j.val/pivot a b j.val else 0
def lInv (N:ℕ) (a b:ℕ→ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>if j.val ≤ i.val then lChain a b j.val i.val else 0

lemma uChain_self (a b:ℕ→ℝ) (i:ℕ):uChain a b i i=1:=by simp [uChain]
lemma lChain_self (a b:ℕ→ℝ) (i:ℕ):lChain a b i i=1:=by simp [lChain]

lemma uChain_left {a b:ℕ→ℝ} {i j:ℕ} (h:i<j):
    uChain a b i j=(a i/pivot a b i)*uChain a b (i+1) j:=by
  unfold uChain
  exact Finset.prod_eq_prod_Ico_succ_bot h _
lemma lChain_left {a b:ℕ→ℝ} {i j:ℕ} (h:i<j):
    lChain a b i j=(b (i+1)/pivot a b i)*lChain a b (i+1) j:=by
  unfold lChain
  exact Finset.prod_eq_prod_Ico_succ_bot h _
lemma uChain_right {a b:ℕ→ℝ} {i j:ℕ} (h:i ≤ j):
    uChain a b i (j+1)=uChain a b i j*(a j/pivot a b j):=by
  unfold uChain
  exact Finset.prod_Ico_succ_top h _
lemma lChain_right {a b:ℕ→ℝ} {i j:ℕ} (h:i ≤ j):
    lChain a b i (j+1)=lChain a b i j*(b (j+1)/pivot a b j):=by
  unfold lChain
  exact Finset.prod_Ico_succ_top h _
lemma uChain_concat {a b:ℕ→ℝ} {i h j:ℕ} (h1:i ≤ h) (h2:h ≤ j):
    uChain a b i h*uChain a b h j=uChain a b i j:=by
  unfold uChain
  exact Finset.prod_Ico_consecutive _ h1 h2
lemma lChain_concat {a b:ℕ→ℝ} {i h j:ℕ} (h1:i ≤ h) (h2:h ≤ j):
    lChain a b i h*lChain a b h j=lChain a b i j:=by
  unfold lChain
  exact Finset.prod_Ico_consecutive _ h1 h2

end
end Tridiag
