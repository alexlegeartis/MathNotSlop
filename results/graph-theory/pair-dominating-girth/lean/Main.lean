import Count
import Extremum
import Blowup
import Logs
open scoped BigOperators
namespace PDG
open Finset

/-- The factor m in the printed cardinal formula is the zeroth singleton. -/
lemma N_formula (k h:ℕ) (hh:0<h):
    N k h=M k h*(∏j∈(range h).erase 0,(M k h).choose (k^j)):=by
  unfold N
  rw [←Finset.mul_prod_erase (range h) (fun j=>(M k h).choose (k^j))
    (Finset.mem_range.mpr hh)]
  simp

lemma sk_cycle_exists {k n:ℕ} (hk:2≤k) (hn:k≤n) {R:Fin n→Fin n→Prop} (H:Sk R k):
    ∃ d,Cycle R d:=by
  have A:n≤2^n:=Nat.lt_two_pow_self.le
  have B:2^n≤k^n:=Nat.pow_le_pow_left hk _
  have C:n≤2^(k^n):=A.trans (Nat.pow_le_pow_right (by decide) (A.trans B))
  obtain ⟨d,_,hd⟩:=upper_at_size hk hn (by omega : 0<n) C H
  exact ⟨d,hd⟩

/-- Full result with the original strict lower constant and integer upper
rounding. The constant 3 works for every k once n≥2^(k^6).
`o=true` gives the oriented version and `o=false` all loopless digraphs.
The maximum is attained by an admissible digraph. -/
theorem pair_dominating_girth_all {k n:ℕ} (hk:2≤k) (hn:2^(k^6)≤n) (o:Bool):
    (∃R:Fin n→Fin n→Prop,Admissible k o R∧girth R=maxGirth n k o) ∧
    iterLog k n-3 < (maxGirth n k o:ℝ) ∧
    maxGirth n k o≤2*upperIndex k n:=by
  obtain ⟨hkn,h3n⟩:=sufficiently_large hk hn
  obtain ⟨rpos,rbound⟩:=upper_index hk h3n
  obtain ⟨h,hh,hbound,hlog⟩:=lower_index hk hn
  obtain ⟨R,hrl,hro,hrs,hrg⟩:=lower_at_size hk hh ((N_double_exp hk).trans hbound)
  have HR:Admissible k o R:=⟨hrl,hrs,fun _=>hro⟩
  have Hb:=values_bdd hk hkn rpos rbound o
  have Hne:(GirthValues n k o).Nonempty:=⟨girth R,R,HR,rfl⟩
  have H1:h<girth R:=girth_gt (sk_cycle_exists hk hkn hrs) hrg
  have H2:girth R≤maxGirth n k o:=max_ge Hb HR
  have H3:((h+1:ℕ):ℝ)≤(maxGirth n k o:ℝ):=by exact_mod_cast (show h+1≤maxGirth n k o by omega)
  exact ⟨max_attained Hne Hb,hlog.trans_le H3,max_upper hk hkn rpos rbound o Hne⟩

/-- Original numerical binary statement for all n≥2^64. -/
theorem korandi_sudakov {n:ℕ} (hn:2^64≤n) (o:Bool):
    (∃R:Fin n→Fin n→Prop,Admissible 2 o R∧girth R=maxGirth n 2 o)∧
    iterLog 2 n-3 < (maxGirth n 2 o:ℝ) ∧
    maxGirth n 2 o≤2*⌈iterLog 2 n⌉₊:=by
  exact pair_dominating_girth_all (by decide) (by simpa using hn) o

lemma nat_le_logBase_iff {b:ℕ} (hb:2≤b) {x:ℝ} (hx:0<x) (r:ℕ):
    (r:ℝ)≤logBase b x ↔ (b:ℝ)^r≤x:=by
  have E:(1:ℝ)<b:=by exact_mod_cast (show 1<b by omega)
  unfold logBase
  rw [le_div_iff₀ (Real.log_pos E),←Real.log_pow]
  exact Real.log_le_log_iff (by positivity) hx

lemma iterLog_six {k n:ℕ} (hk:2≤k) (hn:2^(k^6)≤n): 6 ≤ iterLog k n := by
  obtain ⟨hkn,h3n⟩:=sufficiently_large hk hn
  have hp:(0:ℝ)<n:=by positivity
  have A:((k^6:ℕ):ℝ)≤logBase 2 n:=
    (nat_le_logBase_iff (by decide:2≤2) hp (k^6)).mpr (by exact_mod_cast hn)
  have B:0<logBase 2 n:=lt_trans (by norm_num) (inner_gt_one h3n)
  exact (nat_le_logBase_iff hk B 6).mpr (by exact_mod_cast A)

/-- Explicit multiplicative bounds realizing the asserted Θ(log_k log_2 n)
for each fixed k. This records eventual constants, rather than a heuristic
asymptotic conversion. -/
theorem asymptotic_pair_girth {k:ℕ} (hk:2≤k) (o:Bool):
    ∃ C1 C2:ℝ,0<C1 ∧ 0<C2 ∧ ∃ N0:ℕ,∀ n≥N0,
      C1*iterLog k n≤(maxGirth n k o:ℝ) ∧
      (maxGirth n k o:ℝ)≤C2*iterLog k n:=by
  refine ⟨1/2,4,by norm_num,by norm_num,2^(k^6),?_⟩
  intro n hn
  obtain ⟨_,L,U⟩:=pair_dominating_girth_all hk hn o
  have H:=iterLog_six hk hn
  have C:((upperIndex k n:ℕ):ℝ) < iterLog k n+1:=Nat.ceil_lt_add_one (by linarith)
  have D:(maxGirth n k o:ℝ)≤2*(upperIndex k n:ℕ):=by exact_mod_cast U
  constructor <;> linarith

end PDG

#print axioms PDG.closed_contains_cycle
#print axioms PDG.card_vertex
#print axioms PDG.N_formula
#print axioms PDG.lists_dom
#print axioms PDG.lists_girth
#print axioms PDG.lower_at_size
#print axioms PDG.choose_bound
#print axioms PDG.N_double_exp
#print axioms PDG.power_dom
#print axioms PDG.small_dom_tournament
#print axioms PDG.upper_at_size
#print axioms PDG.sk_cycle_exists
#print axioms PDG.max_attained
#print axioms PDG.pair_dominating_girth_all
#print axioms PDG.korandi_sudakov
#print axioms PDG.asymptotic_pair_girth
