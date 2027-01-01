import Base
import History
open Finset
namespace EPPF
noncomputable section
open scoped Classical

def words (n k : ℕ) (h : Fin n → Prop) : Finset (Fin n → Fin k) :=
  univ.filter (fun f => canonical f ∧ ∀ i, history f i ↔ h i)

def nextHistory {n : ℕ} (h : Fin n → Prop) : Fin (n+1) → Prop :=
  Fin.lastCases True h

@[simp] theorem next_last {n : ℕ} (h : Fin n → Prop) :
    nextHistory h (Fin.last n) := by simp [nextHistory]

@[simp] theorem next_old {n : ℕ} (h : Fin n → Prop) (i : Fin n) :
    nextHistory h i.castSucc ↔ h i := by simp [nextHistory]

theorem fresh_inj {n k : ℕ} : Function.Injective (fresh : (Fin n → Fin k) → _) := by
  intro f g H
  funext i
  have E := congrFun H i.castSucc
  simpa using E

theorem words_fresh (n k : ℕ) (h : Fin n → Prop) :
    words (n+1) (k+1) (nextHistory h) = (words n k h).image fresh := by
  ext g
  simp only [words,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨hg,hh⟩
    obtain ⟨f,⟨hf,he⟩,hu⟩ := fresh_unique hg ((hh (Fin.last n)).mpr (next_last h))
    refine ⟨f,⟨hf,?_⟩,he⟩
    intro i
    simpa [← he] using hh i.castSucc
  · rintro ⟨f,⟨hf,hh⟩,rfl⟩
    refine ⟨canonical_fresh f |>.mpr hf,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using hh j

def histWeight (P : Law) (n k : ℕ) (h : Fin n → Prop) :=
  ∑ f ∈ words n k h, P.p (sizes f)

def Markov (P : Law) : Prop :=
  ∃ q : ℕ → ℕ → ℝ, ∀ n k (h : Fin n → Prop),
    histWeight P (n+1) (k+1) (nextHistory h) = q n k * histWeight P n k h

-- Nacu (arXiv:math/0310091v2, §2 pp4–5, Eq(5), Lemma 4):
-- real linear invertibility of the increment transform at each fixed n,k.
-- g need not itself be a law: the source's triangular matrix has diagonal one.
def NacuInput : Prop :=
  ∀ n k, 0<k → ∀ g : List ℕ→ℝ,
    (∀ h : Fin n → Prop, ∑ f ∈ words n k h, g (sizes f) = 0) →
    ∀ l, l.length=k → total l=n → g l=0

theorem hist_append (P : Law) (n k : ℕ) (h : Fin n → Prop) :
    histWeight P (n+1) (k+1) (nextHistory h) =
      ∑ f ∈ words n k h, P.p (sizes f++[0]) := by
  unfold histWeight
  rw [words_fresh,Finset.sum_image]
  · simp only [sizes_fresh]
  · exact fun _ _ _ _ e=>fresh_inj e

theorem markov_iff_single (N : NacuInput) (P : Law) : Markov P ↔ Single P := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨fun n k => if k=0 then 1 else q n k,?_⟩
    intro l
    cases l with
    | nil =>
      have H := P.cons []
      simp [joins,ext] at H
      simpa using H.symm
    | cons a xs =>
      let l := a::xs
      have hk : 0<l.length := by simp [l]
      have E := N (total l) l.length hk
        (fun m => P.p (m++[0])-q (total l) l.length * P.p m) ?_ l rfl rfl
      · change P.p (l++[0]) = (if l.length=0 then 1 else q (total l) l.length)*P.p l
        simp only [if_neg hk.ne']
        linarith
      · intro h
        rw [sum_sub_distrib,← mul_sum,← hist_append]
        exact sub_eq_zero.mpr (hq (total l) l.length h)
  · rintro ⟨q,hq⟩
    refine ⟨q,?_⟩
    intro n k h
    rw [hist_append,histWeight,mul_sum]
    apply sum_congr rfl
    intro g hg
    have hc := (mem_filter.mp hg).2.1
    rw [hq,sizes_length,show total (sizes g)=n from by
      unfold total
      rw [sizes_length]
      exact sizes_sum hc]
end
end EPPF
