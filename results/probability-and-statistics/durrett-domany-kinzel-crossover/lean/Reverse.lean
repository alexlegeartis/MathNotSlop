import Graph
namespace DK
open Set
def pred (A : Medium) (K : Keep) (s : ℕ) (S : Set ℤ) : Set ℤ :=
 {x | K s x = true ∧ ∃ b : Bool, allow (A s x) b ∧ go x b ∈ S}
lemma reach_inter (A : Medium) (K : Keep) (s : ℕ) (S U : Set ℤ) :
 (reach A K s S ∩ U).Nonempty ↔ (S ∩ pred A K s U).Nonempty := by
 constructor
 · rintro ⟨y,⟨x,hx,b,hk,ha,rfl⟩,hy⟩
   exact ⟨x,hx,hk,b,ha,hy⟩
 · rintro ⟨x,hx,hk,b,ha,hy⟩
   exact ⟨go x b,⟨x,hx,b,hk,ha,rfl⟩,hy⟩
def anc (A : Medium) (K : Keep) (s : ℕ) : ℕ → Set ℤ → Set ℤ
 | 0,S => S
 | t+1,S => anc A K s t (pred A K (s+t) S)
lemma dual (A : Medium) (K : Keep) (s t : ℕ) (S U : Set ℤ) :
 (run A K s S t ∩ U).Nonempty ↔ (S ∩ anc A K s t U).Nonempty := by
 induction t generalizing U with
 | zero => rfl
 | succ t ih => exact (reach_inter A K (s+t) _ U).trans (ih _)
lemma pred_empty (A : Medium) (K : Keep) (s : ℕ) : pred A K s ∅ = ∅ := by
 ext x; simp [pred]
def back (A : Medium) (K : Keep) (s : ℕ) (S : Set ℤ) : ℕ → Set ℤ
 | 0 => S
 | t+1 => pred A K (s+t) (back A K s S t)
def revA (A : Medium) (s t : ℕ) : Medium := fun n => A (s+t-1-n)
def revK (K : Keep) (s t : ℕ) : Keep := fun n => K (s+t-1-n)
lemma back_add (A : Medium) (K : Keep) (s : ℕ) (S : Set ℤ) (t u : ℕ) :
 back A K s S (t+u)=back A K (s+t) (back A K s S t) u := by
 induction u with
 | zero => rfl
 | succ u ih =>
   change pred A K (s+(t+u)) (back A K s S (t+u)) = pred A K ((s+t)+u) (back A K (s+t) (back A K s S t) u)
   rw [ih,Nat.add_assoc]
lemma back_congr (A B : Medium) (K L : Keep) (s t : ℕ) (S : Set ℤ)
 (ha : ∀ i<t, A (s+i)=B (s+i)) (hk : ∀ i<t, K (s+i)=L (s+i)) :
 back A K s S t = back B L s S t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   simp only [back]
   have hh := ih (fun i hi => ha i (by omega)) (fun i hi => hk i (by omega))
   rw [hh]
   unfold pred; rw [ha t (by omega),hk t (by omega)]
lemma reverse_anc (A : Medium) (K : Keep) (s t : ℕ) (S : Set ℤ) :
 anc A K s t S = back (revA A s t) (revK K s t) 0 S t := by
 induction t generalizing S with
 | zero => rfl
 | succ t ih =>
   simp only [anc]
   rw [show t+1=1+t by omega,back_add]
   have E : back (revA A s (1+t)) (revK K s (1+t)) 0 S 1 = pred A K (s+t) S := by
     simp only [back]
     unfold pred revA revK
     simp only [Nat.zero_add]
     rw [show s + (1+t)-1 = s+t by omega]; simp
   rw [E,ih]
   -- compare shifted reversed rows with reverse of the remaining slab
   have hshift : ∀ (B : Medium) (L : Keep) (U : Set ℤ) (n : ℕ),
       back B L 1 U n = back (fun i => B (1+i)) (fun i => L (1+i)) 0 U n := by
     intro B L U n; induction n with
     | zero => rfl
     | succ n h => simp only [back,Nat.zero_add,h]; rfl
   rw [hshift]
   apply back_congr
   · intro i hi; unfold revA; congr 1; omega
   · intro i hi; unfold revK; congr 1; omega

def hasR (a : Env) : ℤ := if a = .left then 0 else 1
def hasL (a : Env) : ℤ := if a = .right then 0 else 1
lemma pred_interval (A : Medium) (s : ℕ) {l r : ℤ} (h : l≤r) :
 pred A alive s (Icc l r) =
 Icc (l-hasR (A s (l-1))) (r-1+hasL (A s r)) := by
 ext x
 constructor
 · rintro ⟨_,b,hb,hx⟩
   change l ≤ go x b ∧ go x b ≤ r at hx
   by_cases e : x=l-1
   · subst x
     cases b
     · simp [go] at hx <;> omega
     · cases hA : A s (l-1) <;> simp_all [allow,hasR,hasL,go] <;> omega
   by_cases e' : x=r
   · subst x
     cases b
     · cases hA : A s r <;> simp_all [allow,hasR,hasL,go] <;> omega
     · simp [go] at hx <;> omega
   have hR : 0 ≤ hasR (A s (l-1)) := by simp [hasR]; split <;> omega
   have hL : 0 ≤ hasL (A s r) := by simp [hasL]; split <;> omega
   cases b <;> simp [go] at hx <;> exact ⟨by omega,by omega⟩
 · rintro ⟨hx,hy⟩
   have hR : 0 ≤ hasR (A s (l-1)) ∧ hasR (A s (l-1)) ≤ 1 := by unfold hasR; split <;> omega
   have hL : 0 ≤ hasL (A s r) ∧ hasL (A s r) ≤ 1 := by unfold hasL; split <;> omega
   refine ⟨rfl,?_⟩
   by_cases e : x=l-1
   · subst x
     refine ⟨true,?_,?_⟩
     · cases ha : A s (l-1) <;> simp_all [hasR,allow] <;> omega
     · simp [go]; omega
   by_cases e' : x=r
   · subst x
     refine ⟨false,?_,?_⟩
     · cases ha : A s r <;> simp_all [hasL,allow] <;> omega
     · simp [go]; omega
   have hm : l≤x ∧ x<r := by omega
   cases ha : A s x
   · exact ⟨false,by simp [ha,allow],by simp [go]; omega⟩
   · exact ⟨true,by simp [ha,allow],by simp [go]; omega⟩
   · exact ⟨false,by simp [ha,allow],by simp [go]; omega⟩
lemma width_step (l r : ℤ) (h : l≤r) (A : Medium) (s : ℕ) :
 (r-1+hasL (A s r))-(l-hasR (A s (l-1)))+1 =
 (r-l+1)-1+hasL (A s r)+hasR (A s (l-1)) := by ring
end DK
