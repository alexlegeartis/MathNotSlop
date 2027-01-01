import Words
import Core
import Weights
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace CompactChain
open scoped BigOperators
noncomputable section

abbrev Layer (l:ℕ) := Word (9+l)
abbrev Rest := BlockSign.Bits 5 × Word 7
abbrev RootParts := Bit × Block × Rest
abbrev Color := Bit × Bit × Block × Bit × Rest
abbrev Vertex := Bit × (Σ l:ℕ, Layer l)
abbrev Point (l:ℕ) := Layer l × Bit
abbrev Data := Σ l:ℕ,Point l
abbrev State := Color × Option Data

def rootEquiv : RootParts ≃ Layer 0 where
  toFun i := Fin.cons i.2.1 (Fin.cons (Fin.cons i.1 i.2.2.1) i.2.2.2)
  invFun u := (u 1 0,u 0,Fin.tail (u 1),Fin.tail (Fin.tail u))
  left_inv := by rintro ⟨e,b,z,w⟩; simp [Fin.cons_succ]
  right_inv := by intro u; simp only; rw [Fin.cons_self_tail]; change Fin.cons (u 0) (Fin.cons (u 1) (Fin.tail (Fin.tail u)))=u; rw [show Fin.cons (u 1) (Fin.tail (Fin.tail u))=Fin.tail u by simpa [Fin.tail] using (Fin.cons_self_tail (Fin.tail u))]; exact Fin.cons_self_tail _

def group (i:Color) : Bit := i.1
def parity (i:Color) : Bit := i.2.1
def branch (i:Color) : Block := i.2.2.1
def pol (i:Color) : Bit := i.2.2.2.1
def rest (i:Color) : Rest := i.2.2.2.2
def root (i:Color) : Layer 0 := rootEquiv (parity i,branch i,rest i)
def other (i:Color) : Bit := group i+1

def code (u:BlockSign.T) : Fin 8 := Fin.ofNat 8 (u.1.val+2*u.2.1.val+4*u.2.2.val)
lemma code_inj : Function.Injective code := by decide +kernel

def typeCode (i:Color) (j:ℕ) : Fin 8 := if j%3=0 then code (BlockSign.split (branch i)).1 else
  if j%3=1 then code (BlockSign.split (branch i)).2 else code (parity i,pol i,0)

def wordSign (i:Color) {n:ℕ} (u:Word n) : ℝ := ∏ j,sign (BlockSign.quad (typeCode i j.val) (u j))
lemma abs_wordSign (i:Color) {n:ℕ} (u:Word n) : |wordSign i u|=1 := by rw [wordSign,Finset.abs_prod];simp [abs_sign]
lemma wordSign_snoc (i:Color) {n:ℕ} (u:Word n) (b:Block) : wordSign i (Fin.snoc u b)=wordSign i u*sign (BlockSign.quad (typeCode i n) b) := by
  simp [wordSign,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
lemma class_equal_of_type {i j:Color} (h₁:parity i=parity j) (h₂:branch i=branch j) (h₃:pol i=pol j) : ∀ k,typeCode i k=typeCode j k := by intro k; simp [typeCode,h₁,h₂,h₃]
lemma type_diff {i j:Color} (h:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) : ∃ k<3,typeCode i k≠typeCode j k := by
  by_contra! h'
  have a:=code_inj (by simpa [typeCode] using h' 0 (by decide))
  have b:=code_inj (by simpa [typeCode] using h' 1 (by decide))
  have c:=code_inj (by simpa [typeCode] using h' 2 (by decide))
  exact h ⟨congrArg (fun z:BlockSign.T=>z.1) c,BlockSign.split.injective (Prod.ext a b),congrArg (fun z:BlockSign.T=>z.2.1) c⟩

lemma class_mod (i:Color) (n:ℕ) : typeCode i n=typeCode i (n%3) := by simp [typeCode,Nat.mod_mod]

def vert (g:Bit) (l:ℕ) (u:Layer l) : Vertex := (g,⟨l,u⟩)
def child {l:ℕ} (u:Layer l) (b:Block) : Layer (l+1) := Fin.snoc u b

def d (l:ℕ) : ℝ := (64:ℝ)^(9+l)
def q (l:ℕ) : ℝ := 1/(6*(2:ℝ)^(l/3))
def lam (l:ℕ) : ℝ := 2/d l
def amp (l:ℕ) : ℝ := Real.sqrt (lam l/q l)
lemma dpos (l:ℕ) : 0<d l := by unfold d;positivity
lemma qpos (l:ℕ) : 0<q l := by unfold q;positivity
lemma lampos (l:ℕ) : 0<lam l := div_pos (by norm_num) (dpos l)
lemma amp_sq (l:ℕ) : q l*(amp l)^2=lam l := by rw [amp,Real.sq_sqrt (div_nonneg (lampos l).le (qpos l).le)];field_simp [(qpos l).ne']
lemma d_succ (l:ℕ) : d (l+1)=64*d l := by unfold d;rw [show 9+(l+1)=9+l+1 by omega,pow_succ];ring
lemma lam_succ (l:ℕ) : 64*lam (l+1)=lam l := by unfold lam;rw [d_succ];field_simp [(dpos l).ne']
lemma card_block : Fintype.card Block=64 := by simp [Block,Fintype.card_fun,ZMod.card]
lemma card_layer (l:ℕ) : (Fintype.card (Layer l):ℝ)=d l := by
  rw [Fintype.card_fun,card_block,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat];rfl
lemma card_point (l:ℕ) : (Fintype.card (Point l):ℝ)=2*d l := by
  rw [Fintype.card_prod,Nat.cast_mul,card_layer,ZMod.card];norm_num;ring
lemma card_rest : (Fintype.card Rest:ℝ)=d 0/128 := by
  simp [Rest,BlockSign.Bits,Fintype.card_prod,Fintype.card_fun,ZMod.card, Fintype.card_fin,card_block,d];norm_num
lemma card_color : (Fintype.card Color:ℝ)=4*d 0 := by
  simp [Color,Fintype.card_prod,Nat.cast_mul,ZMod.card,card_block,card_rest];norm_num [d]

def rootVec (i:Color) : Vertex→₀ℝ := Finsupp.single (vert (group i) 0 (root i)) (sign (pol i))
def parentVec (i:Color) (l:ℕ) (u:Layer l) : Vertex→₀ℝ := Finsupp.single (vert (other i) l u) 1
def childVec (i:Color) (l:ℕ) (u:Layer l) : Vertex→₀ℝ := Finsupp.single (vert (other i) (l+1) (child u (branch i))) (sign (pol i))
def U (i:Color) (l:ℕ) (u:Layer l) : Vertex→₀ℝ := parentVec i l u+childVec i l u
def V (i:Color) (l:ℕ) (u:Layer l) : Vertex→₀ℝ := parentVec i l u-childVec i l u

def active (i:Color) (l:ℕ) : Prop := parity i=(l:Bit)
instance (i:Color) (l:ℕ) : Decidable (active i l) := inferInstanceAs (Decidable (parity i=(l:Bit)))
def noise (B:Color→(l:ℕ)→Layer l→Vertex→₀ℝ) (i:Color) : Option Data→Vertex→₀ℝ
  | none=>0
  | some ⟨l,x⟩ => if active i l then ∑ u:Layer l, (amp l*wordSign i u*char u x) • B i l u else 0

def F (s:State) : Vertex→₀ℝ := rootVec s.1+noise U s.1 s.2
def G (s:State) : Vertex→₀ℝ := -rootVec s.1+noise V s.1 s.2

def weight : State→ℝ
  | (_,none)=>0
  | (_,some ⟨l,_⟩)=>q l/(Fintype.card Color*Fintype.card (Point l))

def p := density F G
lemma weight_pos (i:Color) (l:ℕ) (x:Point l) : 0<weight (i,some ⟨l,x⟩) := by
  change 0<q l / ((Fintype.card Color:ℝ)*(Fintype.card (Point l):ℝ))
  rw [card_color,card_point]
  exact div_pos (qpos l) (mul_pos (mul_pos (by norm_num) (dpos 0)) (mul_pos (by norm_num) (dpos l)))
lemma weight_nonneg (s:State) : 0≤weight s := by
  rcases s with ⟨i,_|⟨l,x⟩⟩
  · simp [weight]
  · exact (weight_pos i l x).le
end
end CompactChain
