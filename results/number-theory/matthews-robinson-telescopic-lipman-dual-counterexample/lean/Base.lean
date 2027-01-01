import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MR
open Set
noncomputable section

def gen (G:Set ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure G
def gens4 : Set ℕ := {77,80,140,245}
def S : AddSubmonoid ℕ := gen gens4
def pairGen (a b:ℕ) : AddSubmonoid ℕ := gen {a,b}

lemma mem_generators {G:Set ℕ} {a:ℕ} (H:a∈G) : a∈gen G :=
  AddSubmonoid.subset_closure H

lemma gen_mul_mem {G:Set ℕ} {a:ℕ} (ha:a∈G) (n:ℕ) : a*n∈gen G := by
  simpa [nsmul_eq_mul,Nat.mul_comm] using (gen G).nsmul_mem (mem_generators ha) n

lemma mem_S_iff (n:ℕ) :
    n∈S ↔ ∃ a b c d:ℕ,n=77*a+80*b+140*c+245*d := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx =>
      simp [gens4] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨1,0,0,0,by norm_num⟩
      · exact ⟨0,1,0,0,by norm_num⟩
      · exact ⟨0,0,1,0,by norm_num⟩
      · exact ⟨0,0,0,1,by norm_num⟩
    | zero=>exact ⟨0,0,0,0,by norm_num⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a,b,c,d,ha⟩:=ihx
      obtain ⟨e,f,g,h,hb⟩:=ihy
      exact ⟨a+e,b+f,c+g,d+h,by omega⟩
  · rintro ⟨a,b,c,d,rfl⟩
    exact S.add_mem (S.add_mem (S.add_mem
      (gen_mul_mem (G:=gens4) (by simp [gens4]) a)
      (gen_mul_mem (G:=gens4) (by simp [gens4]) b))
      (gen_mul_mem (G:=gens4) (by simp [gens4]) c))
      (gen_mul_mem (G:=gens4) (by simp [gens4]) d)

lemma mem_pair_iff (a b n:ℕ) : n∈pairGen a b ↔ ∃ x y:ℕ,n=a*x+b*y := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem z hz =>
      simp at hz
      rcases hz with rfl|rfl
      · exact ⟨1,0,by simp⟩
      · exact ⟨0,1,by simp⟩
    | zero=>exact ⟨0,0,by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a₁,b₁,ha⟩:=ihx
      obtain ⟨a₂,b₂,hb⟩:=ihy
      exact ⟨a₁+a₂,b₁+b₂,by rw [ha,hb];ring⟩
  · rintro ⟨x,y,rfl⟩
    exact (pairGen a b).add_mem
      (gen_mul_mem (G:={a,b}) (by simp) x)
      (gen_mul_mem (G:={a,b}) (by simp) y)

/-- Atoms are exactly the minimal positive generators of a numerical
    semigroup. This definition avoids selecting a list noncanonically. -/
def Atom (T:AddSubmonoid ℕ) (n:ℕ) : Prop :=
  n∈T ∧ 0<n ∧ ∀ x y:ℕ,x∈T→y∈T→0<x→0<y→n≠x+y

def atoms (T:AddSubmonoid ℕ) : Set ℕ := {n | Atom T n}

lemma atom_mem_gen {G:Set ℕ} {n:ℕ} (H:Atom (gen G) n) : n∈G := by
  have E:∀ n∈gen G, n=0 ∨ n∈G ∨
      ∃ x y:ℕ,x∈gen G ∧ y∈gen G ∧ 0<x ∧ 0<y ∧ n=x+y:=by
    intro n hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx=>exact Or.inr (Or.inl hx)
    | zero=>exact Or.inl rfl
    | add x y hx hy ihx ihy=>
      by_cases h0:x=0
      · simpa [h0] using ihy
      · by_cases h1:y=0
        · simpa [h1] using ihx
        · exact Or.inr (Or.inr ⟨x,y,hx,hy,Nat.pos_of_ne_zero h0,Nat.pos_of_ne_zero h1,rfl⟩)
  rcases E n H.1 with h|h|⟨x,y,hx,hy,hxp,hyp,hxy⟩
  · exact False.elim (Nat.ne_of_gt H.2.1 h)
  · exact h
  · exact False.elim (H.2.2 x y hx hy hxp hyp hxy)

lemma min_S (n:ℕ) (hn:n∈S) (hp:0<n) : 77≤n := by
  obtain ⟨a,b,c,d,H⟩:=(mem_S_iff n).mp hn
  have E:1≤a+b+c+d:=by omega
  omega

lemma atom_S_eq : atoms S=gens4 := by
  ext n
  constructor
  · exact atom_mem_gen
  · intro hn
    have Hn:n∈S:=mem_generators hn
    have hp:0<n:=by
      simp [gens4] at hn
      rcases hn with rfl|rfl|rfl|rfl <;> decide
    refine ⟨Hn,hp,?_⟩
    intro x y hx hy hxp hyp eq
    have hx77:=min_S x hx hxp
    have hy77:=min_S y hy hyp
    simp [gens4] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · omega
    · omega
    · omega
    · obtain ⟨a,b,c,d,Hx⟩:=(mem_S_iff x).mp hx
      obtain ⟨e,f,g,h,Hy⟩:=(mem_S_iff y).mp hy
      have Hd:d=0:=by omega
      have Hh:h=0:=by omega
      have C:c+g≤1:=by omega
      by_cases Ez:c+g=0
      · have AA:a+e+b+f≤3:=by omega
        omega
      · have E1:c+g=1:=by omega
        have AA:a+e+b+f≤1:=by omega
        omega

lemma pair3_atoms (b:ℕ) (hb:3<b) (hb3:¬3∣b) : atoms (pairGen 3 b)={3,b} := by
  ext n
  constructor
  · exact atom_mem_gen
  · intro hn
    have Hn:n∈pairGen 3 b:=mem_generators hn
    have hp:0<n:=by simp at hn; rcases hn with rfl|rfl <;> omega
    refine ⟨Hn,hp,?_⟩
    intro x y hx hy hxp hyp eq
    obtain ⟨u,v,Hu⟩:=(mem_pair_iff 3 b x).mp hx
    obtain ⟨u',v',Hu'⟩:=(mem_pair_iff 3 b y).mp hy
    simp at hn
    rcases hn with hn|hn
    · rw [hn] at eq
      have hnot1: v=0:=by
        by_contra hv
        have hh:b≤b*v:=Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hv)
        omega
      have hnot2:v'=0:=by
        by_contra hv
        have hh:b≤b*v':=Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hv)
        omega
      rw [hnot1,Nat.mul_zero] at Hu
      rw [hnot2,Nat.mul_zero] at Hu'
      omega
    · rw [hn] at eq
      have E:b=3*(u+u')+b*(v+v'):=eq.trans (by rw [Hu,Hu'];ring)
      by_cases H:v+v'=0
      · apply hb3
        exact ⟨u+u',by simpa [H] using E⟩
      · have hbV:b≤b*(v+v'):=Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero H)
        have huu:u+u'=0:=by omega
        have vv:v+v'≤1:=by
          by_contra HH
          push_neg at HH
          have HH':2*b≤(v+v')*b:=Nat.mul_le_mul_right _ HH
          rw [Nat.mul_comm (v+v') b] at HH'
          omega
        have hv1:v=0∨v'=0:=by omega
        rcases hv1 with hv|hv
        · have :u=0:=by omega
          simp [this,hv] at Hu
          omega
        · have :u'=0:=by omega
          simp [this,hv] at Hu'
          omega

/-- Actual dual and Lipman operators on additive submonoids of N₀. -/
def dual (T:AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier:={n|∀ t:ℕ,t∈T→0<t→n+t∈T}
  zero_mem':=by intro t ht _;simpa using ht
  add_mem':=by
    intro x y hx hy t ht h0
    have H:=hy t ht h0
    simpa [Nat.add_assoc] using hx (y+t) H (by omega)

def multiplicity (T:AddSubmonoid ℕ) : ℕ := sInf {n|n∈T ∧ 0<n}
def lipman (T:AddSubmonoid ℕ) : AddSubmonoid ℕ :=
  gen ({multiplicity T} ∪ ((fun a=>a-multiplicity T) '' atoms T))

def Biter (T:AddSubmonoid ℕ) : ℕ→AddSubmonoid ℕ
  | 0=>T
  | n+1=>dual (Biter T n)

def Liter (T:AddSubmonoid ℕ) : ℕ→AddSubmonoid ℕ
  | 0=>T
  | n+1=>lipman (Liter T n)

lemma included_dual (T:AddSubmonoid ℕ) : T≤dual T := by
  intro x hx t ht _
  exact T.add_mem hx ht

lemma mult_eq {T:AddSubmonoid ℕ} {m:ℕ} (hm:m∈T) (hp:0<m)
    (H:∀ t,t∈T→0<t→m≤t) : multiplicity T=m := by
  have hset:{n|n∈T ∧ 0<n}.Nonempty:=⟨m,hm,hp⟩
  apply le_antisymm (Nat.sInf_le (show m∈{n|n∈T ∧ 0<n} from ⟨hm,hp⟩))
  exact H _ (Nat.sInf_mem hset).1 (Nat.sInf_mem hset).2

lemma mult_S : multiplicity S=77 :=
  mult_eq ((mem_S_iff 77).mpr ⟨1,0,0,0,by norm_num⟩) (by decide) min_S

lemma mult_pair3 (b:ℕ) (hb:3<b) : multiplicity (pairGen 3 b)=3 := by
  apply mult_eq ((mem_pair_iff 3 b 3).mpr ⟨1,0,by simp⟩) (by decide)
  intro n hn hp
  obtain ⟨u,v,H⟩:=(mem_pair_iff 3 b n).mp hn
  by_cases hv:v=0
  · simp [hv] at H
    omega
  · have :=Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hv)
    omega

end
end MR

