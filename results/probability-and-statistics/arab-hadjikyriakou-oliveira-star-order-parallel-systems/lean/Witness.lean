import EndpointProof
import Triples
import OpenRates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.IntervalCases
open Set Filter
open scoped BigOperators Topology
namespace ExpStar
noncomputable section

/-- Convenient polynomial form of the endpoint obstruction; the scale is the
positive real n-th root of the product ratio. -/
theorem endpoint_products {ι:Type*} [Fintype ι] [Nonempty ι] {lam theta:ι→ℝ}
    (hl:PositiveRates lam) (hth:PositiveRates theta) {b:ℝ} (hb:0<b) (hmin:∀ i,b≤theta i)
    (i:ι) (hprod:ratesProd theta< ratesProd lam) (hsum:ratesSum lam=ratesSum theta)
    (hgap:(lam i)^(Fintype.card ι)*ratesProd theta<b^(Fintype.card ι)*ratesProd lam) :
    ¬Star lam theta ∧ ¬Star theta lam := by
  let n:=Fintype.card ι
  have hn : n≠0:=Fintype.card_ne_zero
  have hnR:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp:=ratesProd_pos hl
  have hq:=ratesProd_pos hth
  let x:=ratesProd lam/ratesProd theta
  have hx:1<x:=(one_lt_div₀ hq).mpr hprod
  let c:=x^(1/(n:ℝ))
  have hc:1<c:=Real.one_lt_rpow hx (one_div_pos.mpr hnR)
  have he:c^n=x:=by
    dsimp [c]
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_lt_one.trans hx).le,one_div,inv_mul_cancel₀ hnR.ne',Real.rpow_one]
  have Hprod:ratesProd lam=c^n*ratesProd theta:=by rw [he]; dsimp [x]; field_simp [hq.ne']
  have Hlt:(lam i/b)^n<c^n:=by
    rw [div_pow,he]
    exact (div_lt_div_iff₀ (pow_pos hb _) hq).mpr (by simpa only [mul_comm (ratesProd lam)] using hgap)
  have Hlt':lam i/b<c:=(pow_lt_pow_iff_left₀ (div_nonneg (hl i).le hb.le) (zero_lt_one.trans hc).le hn).mp Hlt
  exact endpoint_incomparable hl hth hc hb hmin i ((div_lt_iff₀ hb).mp Hlt') Hprod hsum

theorem triple_incomparable (m:ℕ) :
    PositiveRates (tr m 3 4) ∧ PositiveRates (tr m 2 5) ∧ Majorized (tr m 3 4) (tr m 2 5) ∧
    ¬Star (tr m 3 4) (tr m 2 5) ∧ ¬Star (tr m 2 5) (tr m 3 4) := by
  obtain ⟨hmaj,hprod⟩:=triple_example m
  have hl:=tr_pos (n:=m) (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<4)
  have hth:=tr_pos (n:=m) (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<5)
  have hmin:∀ i:Fin (m+3),(1:ℝ)≤ tr m 2 5 i:=by
    intro i
    have H:=hmaj.2.1 (Fin.zero_le i)
    simpa [tr] using H
  have hgap: (tr m 3 4 0)^(Fintype.card (Fin (m+3)))*ratesProd (tr m 2 5) <
      (1:ℝ)^(Fintype.card (Fin (m+3)))*ratesProd (tr m 3 4) := by simpa [tr,ratesProd] using hprod
  exact ⟨hl,hth,hmaj,endpoint_products hl hth zero_lt_one hmin 0 hprod hmaj.2.2.1 hgap⟩

/-- The exact n≥3 statement, not just numerical three/four-component cases. -/
theorem every_n_incomparable (n:ℕ) (hn:3≤n) :
    ∃ lam theta:Fin n→ℝ, PositiveRates lam ∧ PositiveRates theta ∧ Majorized lam theta ∧ ¬Star lam theta ∧ ¬Star theta lam := by
  obtain ⟨m,hm⟩:∃ m:ℕ,n=m+3:=⟨n-3,by omega⟩
  subst n
  exact ⟨tr m 3 4,tr m 2 5,triple_incomparable m⟩

def lam4 : Fin 4→ℝ := ![101,300,399,500]
def theta4 : Fin 4→ℝ := ![100,200,400,600]
lemma four_pos : PositiveRates lam4 ∧ PositiveRates theta4 := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [lam4,theta4]
lemma four_distinct : ∀ i j:Fin 4,lam4 i≠theta4 j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [lam4,theta4]
lemma four_major : StrictMajorized lam4 theta4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [lam4] at *
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [theta4] at *
  · norm_num [lam4,theta4,Fin.sum_univ_succ]
  · intro k hk hkn
    interval_cases k <;> norm_num [Finset.sum_filter,lam4,theta4,Fin.sum_univ_succ]
lemma four_prod : ratesProd theta4< ratesProd lam4 := by norm_num [ratesProd,lam4,theta4,Fin.prod_univ_succ]
lemma four_gap : (lam4 0)^4*ratesProd theta4<(theta4 0)^4*ratesProd lam4 := by norm_num [ratesProd,lam4,theta4,Fin.prod_univ_succ]
lemma four_ratios : ratesProd lam4/ratesProd theta4>5/4 ∧ (5/4:ℝ)>(101/100:ℝ)^4 := by
  norm_num [ratesProd,lam4,theta4,Fin.prod_univ_succ]

theorem four_incomparable : ¬Star lam4 theta4 ∧ ¬Star theta4 lam4 := by
  have hmin:∀ i:Fin 4,theta4 0≤theta4 i:=fun i=>four_major.2.1.monotone (Fin.zero_le i)
  exact endpoint_products four_pos.1 four_pos.2 (four_pos.2 0) hmin 0 four_prod four_major.2.2.1 (by simpa using four_gap)

/-- A genuinely relatively open equal-total set of four-component strict
majorization pairs with all eight rate values distinct. -/
theorem four_open : ∃ U:Set (PairR 4), IsOpen U ∧ (lam4,theta4)∈U ∧
    ∀ q∈U, (∑ i,q.1 i)=(∑ i,q.2 i) →
       PositiveRates q.1 ∧ PositiveRates q.2 ∧ StrictMajorized q.1 q.2 ∧
       (∀ i j,q.1 i≠q.2 j) ∧ ¬Star q.1 q.2 ∧ ¬Star q.2 q.1 := by
  let p:PairR 4:=(lam4,theta4)
  have hcL:Continuous (fun q:PairR 4=>ratesProd q.1):=by unfold ratesProd; fun_prop
  have hcR:Continuous (fun q:PairR 4=>ratesProd q.2):=by unfold ratesProd; fun_prop
  have hgL:Continuous (fun q:PairR 4=>(q.1 0)^4*ratesProd q.2):=by fun_prop
  have hgR:Continuous (fun q:PairR 4=>(q.2 0)^4*ratesProd q.1):=by fun_prop
  have hnear:∀ᶠ q in 𝓝 p,(∑ i,q.1 i)=(∑ i,q.2 i) →
       PositiveRates q.1 ∧ PositiveRates q.2 ∧ StrictMajorized q.1 q.2 ∧
       (∀ i j,q.1 i≠q.2 j) ∧ ¬Star q.1 q.2 ∧ ¬Star q.2 q.1 := by
    filter_upwards [near_pos (u:=p) Prod.fst continuous_fst four_pos.1,
      near_pos (u:=p) Prod.snd continuous_snd four_pos.2,near_maj (p:=p) four_major,
      near_distinct (p:=p) four_distinct,
      (isOpen_lt hcR hcL).eventually_mem (x:=p) four_prod,
      (isOpen_lt hgL hgR).eventually_mem (x:=p) four_gap] with q hL hR hmaj hd hp hg
    intro hsum
    have H:=hmaj hsum
    have hmin:∀ i:Fin 4,q.2 0≤q.2 i:=fun i=>H.2.1.monotone (Fin.zero_le i)
    exact ⟨hL,hR,H,hd,endpoint_products hL hR (hR 0) hmin 0 hp hsum (by simpa using hg)⟩
  obtain ⟨U,hsub,hopen,hp⟩:=mem_nhds_iff.mp hnear
  exact ⟨U,hopen,hp,fun q hq=>hsub hq⟩
end
end ExpStar
