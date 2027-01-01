import FlyBridge
open Finset
open scoped BigOperators
namespace Readdy.Fly

-- Use a separate type, so the order below is the doubled butterfly order,
-- not the linear order inherited from Fin 18.
def Vertex := Fin 18
instance : Fintype Vertex := inferInstanceAs (Fintype (Fin 18))
instance : DecidableEq Vertex := inferInstanceAs (DecidableEq (Fin 18))
def v (i : Fin 18) : Vertex := i
def code (x : Vertex) : Fin 18 := x

lemma le_reflB : ∀ a : Fin 18, leB a a=true := by decide +kernel
lemma le_transB : ∀ a b c : Fin 18, leB a b=true → leB b c=true → leB a c=true := by decide +kernel
lemma le_antisymmB : ∀ a b : Fin 18,leB a b=true → leB b a=true → a=b := by decide +kernel
lemma le_botB : ∀ a : Fin 18,leB 0 a=true := by decide +kernel
lemma le_topB : ∀ a : Fin 18,leB a 17=true := by decide +kernel
lemma rankB : ∀ a b : Fin 18,leB a b=true → a≠b → rk a < rk b := by decide +kernel

instance : LE Vertex := ⟨fun a b=>leB (code a) (code b)=true⟩
instance : DecidableLE Vertex := fun a b=>inferInstanceAs (Decidable (leB (code a) (code b)=true))
instance : PartialOrder Vertex where
  le_refl a := le_reflB (code a)
  le_trans a b c := le_transB (code a) (code b) (code c)
  le_antisymm a b := le_antisymmB (code a) (code b)
instance : OrderBot Vertex where
  bot := v 0
  bot_le x := le_botB (code x)
instance : OrderTop Vertex where
  top := v 17
  le_top x := le_topB (code x)

lemma vertex_le (a b : Vertex) : a≤b ↔ leB (code a) (code b)=true := Iff.rfl

def data : RankData Vertex := ⟨5,fun a=>rk (code a),fun a b h=>rankB (code a) (code b) h.le h.ne,rfl,rfl⟩

@[simp] lemma data_R : data.R=5 := rfl
@[simp] lemma data_rank (x : Vertex) : data.ρ x=rk (code x) := rfl

-- The explicit finite verification of the signed interval sums is transported
-- to the genuine partial order using the equivalence a<b iff a≤b and a≠b.
lemma pred_eq (a b : Vertex) : predecessors a b=(before (code a) (code b) : Finset Vertex) := by
  ext x
  change (x∈predecessors a b)↔code x∈before (code a) (code b)
  rw [mem_predecessors]
  simp only [before,mem_filter,mem_univ,true_and]
  rw [lt_iff_le_and_ne,vertex_le,vertex_le]
  rfl

lemma fly_eulerian : Eulerian data := by
  apply interval_sign data
  intro a b hab hne
  rw [pred_eq]
  exact reccheck (code a) (code b) hab hne

def rankNodes (i:ℕ) : Finset (Fin 18) := univ.filter (fun x=>rk x=i)
def nextNodes (i:ℕ) (x:Fin 18) : Finset (Fin 18) := univ.filter (fun y=>rk y=i+1 ∧ leB x y=true)
def prevNodes (i:ℕ) (y:Fin 18) : Finset (Fin 18) := univ.filter (fun x=>rk x=i ∧ leB x y=true)
def prefixNodes (i:ℕ) : Finset (Fin 18) := univ.filter (fun x=>rk x ≤ i)

lemma rank_counts : ∀ i:Fin 6,(univ.filter (fun x:Fin 18=>rk x=i.val)).card=
    if i.val=0 ∨ i.val=5 then 1 else 4 := by decide +kernel

lemma fly_rank_count {i:ℕ} (hi:i≤5) : (rankSet data i).card=if i=0 ∨ i=5 then 1 else 4 := by
  classical
  have he : rankSet data i=(rankNodes i : Finset Vertex) := by
    ext x
    rw [mem_rankSet,data_rank]
    have h : code x ∈ rankNodes i ↔ rk (code x)=i := by simp [rankNodes]
    exact h.symm
  rw [he]; exact rank_counts ⟨i,by omega⟩

lemma fly_nonempty {i:ℕ} (hi:i≤data.R) : (rankSet data i).Nonempty := by
  apply card_pos.mp
  rw [fly_rank_count (by simpa using hi)]
  split <;> omega

lemma fly_biregular {i:ℕ} (hi:i<data.R) : biregular data i := by
  classical
  have hi' : i<5 := hi
  let j : Fin 5 := ⟨i,hi'⟩
  obtain ⟨hup,hdown⟩ := degreeCert j
  refine ⟨if i=0 then 4 else if i=4 then 1 else 2,if i=0 then 1 else if i=4 then 4 else 2,?_,?_,?_,?_⟩
  · split <;> (try split) <;> omega
  · split <;> (try split) <;> omega
  · intro x hx
    have H := (mem_rankSet data i x).mp hx
    have he : univ.filter (fun y=>adjacent data i x y) =
      (nextNodes i (code x):Finset Vertex) := by
      ext y
      have h : code y ∈ nextNodes i (code x) ↔ rk (code y)=i+1 ∧ leB (code x) (code y)=true := by simp [nextNodes]
      simp only [mem_filter,mem_univ,true_and,adjacent,H,data_rank,vertex_le]
      exact h.symm
    rw [upDegree,he]
    exact hup (code x) H
  · intro y hy
    have H := (mem_rankSet data (i+1) y).mp hy
    have he : univ.filter (fun x=>adjacent data i x y) =
      (prevNodes i (code y):Finset Vertex) := by
      ext x
      have h : code x ∈ prevNodes i (code y) ↔ rk (code x)=i ∧ leB (code x) (code y)=true := by simp [prevNodes]
      simp only [mem_filter,mem_univ,true_and,adjacent,H,data_rank,vertex_le]
      exact h.symm
    rw [downDegree,he]
    exact hdown (code y) H

-- The complete explicit ideal itself, not just an abstract profile vector.
def I : Finset Vertex := chosen
lemma fly_lower : lowerIdeal I := by
  refine ⟨⟨v 0,?_⟩,?_,?_⟩
  · change (0:Fin 18)∈chosen; decide +kernel
  · change (17:Fin 18)∉chosen; decide +kernel
  · intro x hx y hy; exact chosen_lower (code y) (code x) hx hy
lemma fly_value : idealMu data I=3 := by
  unfold idealMu
  simp_rw [eulerian_bottom data fly_eulerian]
  exact witness
lemma fly_prefix_value {k:ℕ} (hk:k<5) :
    ∑ x∈prefixIdeal data k,botMu data x = if k%2=0 then 1 else -3 := by
  classical
  have he : prefixIdeal data k=(prefixNodes k:Finset Vertex) := by
    ext x
    rw [mem_prefix,data_rank]
    have h : code x ∈ prefixNodes k ↔ rk (code x) ≤ k := by simp [prefixNodes]
    exact h.symm
  rw [he]
  simp_rw [eulerian_bottom data fly_eulerian]
  exact prefixes ⟨k,hk⟩

-- All required original hypotheses hold, including unimodal rank numbers.
theorem doubled_butterfly_counterexample :
    Eulerian data ∧ (∀ i≤data.R,(rankSet data i).Nonempty) ∧ (∀ i<data.R,biregular data i) ∧
    (∀ i<4,(rankSet data i).card≤(rankSet data (i+1)).card) ∧
    (rankSet data 5).card≤(rankSet data 4).card ∧
    lowerIdeal I ∧ (∀ k,I≠prefixIdeal data k) ∧
    ∀ J,lowerIdeal J → |(idealMu data J:ℝ)|≤|(idealMu data I:ℝ)| := by
  refine ⟨fly_eulerian,fun _ h=>fly_nonempty h,fun _ h=>fly_biregular h,?_,?_,?_⟩
  · intro i hi
    rw [fly_rank_count (by omega),fly_rank_count (by omega)]
    split <;> (try split) <;> omega
  · rw [fly_rank_count (by omega : 5≤5),fly_rank_count (by omega : 4≤5)]; norm_num
  · apply nonprefix_optimal data I fly_eulerian (by decide : 0<5) (fun _ h=>fly_nonempty h) (fun _ h=>fly_biregular h) ?_ fly_lower fly_value (a:=v 5) (b:=v 7)
    · exact split_rank.1
    · exact split_rank.2.1
    · exact split_rank.2.2
    · intro k hk
      have H := fly_prefix_value (show k<5 from hk)
      unfold idealMu; rw [H]
      split <;> norm_num
end Readdy.Fly
