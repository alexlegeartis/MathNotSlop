import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Image

noncomputable section
open Finset
open scoped BigOperators
namespace Lauritzen

-- h is the number of omitted initial coordinates; the first weight is h+1.
def stat (h:ℕ) : List ℕ→ℕ
  | []=>0
  | a::x=>(h+1)*a+stat (h+1) x

def weight : List ℕ→ℝ
  | []=>1
  | a::x=>((a.factorial:ℝ)⁻¹)*weight x

lemma stat_append (h:ℕ) (x y:List ℕ) : stat h (x++y)=stat h x+stat (h+x.length) y := by
  induction x generalizing h with
  | nil => simp [stat]
  | cons a x ih => simp only [List.cons_append,stat,ih,List.length_cons]; rw [show h+(x.length+1)=h+1+x.length by omega]; omega
lemma weight_append (x y:List ℕ) : weight (x++y)=weight x*weight y := by
  induction x with
  | nil => simp [weight]
  | cons a x ih => simp [weight,ih,mul_assoc]
lemma weight_pos (x:List ℕ) : 0<weight x := by
  induction x with
  | nil => exact zero_lt_one
  | cons a x ih =>
    rw [weight]
    exact mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos a)) ih

-- Finite fiber, with an explicit bounded enumeration. Membership below
-- proves that it is exactly the original factorial-weighted fiber.
def fiber : ℕ→ℕ→ℕ→Finset (List ℕ)
  | _,0,t=>if t=0 then {[]} else ∅
  | h,d+1,t=>(range (t+1)).biUnion fun a=>
      if (h+1)*a≤t then (fiber (h+1) d (t-(h+1)*a)).image (List.cons a) else ∅

@[simp] lemma mem_fiber (h d t:ℕ) (x:List ℕ) : x∈fiber h d t↔x.length=d ∧ stat h x=t := by
  induction d generalizing h t x with
  | zero =>
    cases x <;> by_cases ht:t=0 <;> simp [fiber,stat,ht,eq_comm]
  | succ d ih =>
    cases x with
    | nil =>
      rw [fiber]; simp only [mem_biUnion,mem_range,List.length_nil,Nat.zero_ne_add_one,false_and,iff_false]
      rintro ⟨a,ha,h⟩
      split_ifs at h
      · obtain ⟨y,hy,he⟩:=mem_image.mp h; cases he
      · exact notMem_empty _ h
    | cons a x =>
      rw [fiber]; simp only [mem_biUnion,mem_range,List.length_cons,stat,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨b,hb,h⟩
        split_ifs at h with hb'
        · obtain ⟨y,hy,he⟩:=mem_image.mp h
          have ⟨hab,hxy⟩:=List.cons.inj he
          subst b y
          obtain ⟨hl,hs⟩:=(ih _ _ _).mp hy
          exact ⟨hl,by omega⟩
        · exact (notMem_empty _ h).elim
      · rintro ⟨hl,hs⟩
        have hle : (h+1)*a≤t := by omega
        have ha : a≤t := (Nat.le_mul_of_pos_left a (by omega : 0<h+1)).trans hle
        refine ⟨a,by omega,?_⟩
        rw [if_pos hle]
        exact mem_image.mpr ⟨x,(ih _ _ _).mpr ⟨hl,by omega⟩,rfl⟩

def coeff (h d t:ℕ) : ℝ := ∑ x∈fiber h d t,weight x
lemma coeff_nonneg (h d t:ℕ) : 0≤coeff h d t := sum_nonneg fun x _=>(weight_pos x).le
lemma coeff_pos_of_mem {h d t:ℕ} {x:List ℕ} (hx:x∈fiber h d t) : 0<coeff h d t :=
  (weight_pos x).trans_le (single_le_sum (fun y _=>(weight_pos y).le) hx)
lemma stat_replicate_zero (h d:ℕ) : stat h (List.replicate d 0)=0 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,stat,ih]
lemma coeff_full_pos {n:ℕ} (hn:0<n) (t:ℕ) : 0<coeff 0 n t := by
  have hx : t::List.replicate (n-1) 0 ∈ fiber 0 n t := by
    rw [mem_fiber]; simp [stat,stat_replicate_zero]; omega
  exact coeff_pos_of_mem hx
lemma weight_rep_zero (d:ℕ) : weight (List.replicate d 0)=1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,weight,ih]

-- Marginal of the original conditional kernel, on a specified entire prefix x.
def selects (x z:List ℕ) : Prop := z.take x.length=x
instance (x z:List ℕ) : Decidable (selects x z) := inferInstanceAs (Decidable (z.take x.length=x))
def prefFiber (n t:ℕ) (x:List ℕ) : Finset (List ℕ) := (fiber 0 n t).filter (selects x)
def kernel (n t:ℕ) (x:List ℕ) : ℝ := (∑ z∈prefFiber n t x,weight z)/coeff 0 n t

lemma prefFiber_append {n t:ℕ} {x:List ℕ} (hk:x.length≤n) (hs:stat 0 x≤t) :
    prefFiber n t x=(fiber x.length (n-x.length) (t-stat 0 x)).image (fun y=>x++y) := by
  ext z
  rw [prefFiber,mem_filter,mem_fiber,mem_image]
  constructor
  · rintro ⟨⟨hlen,hstat⟩,hp⟩
    have hp' : z.take x.length=x := hp
    let y:=z.drop x.length
    have he : x++y=z := by rw [←hp']; exact List.take_append_drop _ _
    have hlen' : y.length=n-x.length := by simp [y,hlen]
    have hs' : stat x.length y=t-stat 0 x := by
      have H:=congrArg (stat 0) he; rw [stat_append,zero_add,hstat] at H; omega
    exact ⟨y,(mem_fiber _ _ _ _).mpr ⟨hlen',hs'⟩,he⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hlen,hstat⟩:=(mem_fiber _ _ _ _).mp hy
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [hlen]; omega
    · rw [stat_append,zero_add,hstat]; omega
    · unfold selects; simp
lemma prefFiber_empty_of_stat {n t:ℕ} {x:List ℕ} (hs:t<stat 0 x) : prefFiber n t x=∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro z hz
  rw [prefFiber,mem_filter,mem_fiber] at hz
  have hp : z.take x.length=x := hz.2
  have he : x++z.drop x.length=z := (congrArg (fun l=>l++z.drop x.length) hp.symm).trans (List.take_append_drop _ _)
  have H:=congrArg (stat 0) he; rw [stat_append,zero_add,hz.1.2] at H; omega
lemma prefFiber_empty_of_length {n t:ℕ} {x:List ℕ} (hs:n<x.length) : prefFiber n t x=∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro z hz
  rw [prefFiber,mem_filter,mem_fiber] at hz
  have hp : z.take x.length=x := hz.2
  have H:=congrArg List.length hp; simp [List.length_take,hz.1.1] at H; omega
lemma kernel_factor {n t:ℕ} {x:List ℕ} (hk:x.length≤n) (hs:stat 0 x≤t) :
    kernel n t x=weight x*coeff x.length (n-x.length) (t-stat 0 x)/coeff 0 n t := by
  rw [kernel,prefFiber_append hk hs,sum_image]
  · simp_rw [weight_append,←mul_sum,coeff]
  · intro a _ b _ he; exact (List.append_right_inj x).mp he
lemma kernel_stat_zero {n t:ℕ} {x:List ℕ} (hs:t<stat 0 x) : kernel n t x=0:=by simp [kernel,prefFiber_empty_of_stat hs]

end Lauritzen
