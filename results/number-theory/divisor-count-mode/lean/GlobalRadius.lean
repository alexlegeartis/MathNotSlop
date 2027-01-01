import Weight
import Radius
import PolyTail

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

lemma localF_radius {z:ℂ} {M:ℕ} (h:‖z‖≤(M:ℝ)) (e:ℕ): ‖localF z e‖≤((e:ℝ)+1)^M:=by
  unfold localF; split_ifs; exact localRadius h e; simp; positivity

lemma local_weight_radius (M:ℕ) (L:ℂ→ℕ→ℂ) (h0:∀z,L z 0=1) (h1:∀z,L z 1=z)
    (hL:∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M) : ∃ D:ℝ,0≤D ∧ ∀ z,‖z‖≤(M:ℝ)→∀ p:ℕ,p.Prime→
    Summable (fun e:ℕ=>weight L z (p^e)) ∧ (∑' e:ℕ,weight L z (p^e))≤1+D*(p:ℝ)^(-(3/2):ℝ) := by
  obtain ⟨D,hD,H⟩:=polyTail (M+M+1)
  refine ⟨D,hD,?_⟩; intro z hz p hp
  let q:ℝ:=(p:ℝ)^(-(3/4):ℝ)
  obtain ⟨hq0,hq1⟩:=q_bound hp
  obtain ⟨hs,ht⟩:=H q hq0 hq1
  let W:ℕ→ℝ:=fun e=>ite (e=0) 1 0+(if e<2 then 0 else ((e:ℝ)+1)^(M+M+1)*q^e)
  have hone : Summable (fun e:ℕ=>if e=0 then (1:ℝ) else 0) := (hasSum_ite_eq 0 (1:ℝ)).summable
  have hw:Summable W:=hone.add hs
  have hb (e:ℕ):weight L z (p^e)≤W e:=by
    rw [weight_pp L h0 z hp]; by_cases he:e=0
    · simp [he,W,res_zero L h0]
    by_cases he':e=1
    · simp [he',W,res_one L h0 h1]
    simp only [W,if_neg he,zero_add,if_neg (show ¬e<2 by omega)]
    exact mul_le_mul_of_nonneg_right (resRadius L hz (hL z hz) e) (pow_nonneg hq0 _)
  have hsW:=Summable.of_nonneg_of_le (fun e=>weight_nonneg L z _) hb hw
  refine ⟨hsW,(hsW.tsum_le_tsum hb hw).trans ?_⟩
  unfold W; rw [Summable.tsum_add hone hs,tsum_ite_eq]
  have he:q^2=(p:ℝ)^(-(3/2):ℝ):=by unfold q; rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤p)]; norm_num
  rw [←he]; linarith

-- A uniform bound over all finite subsets of ℕ, using the existing finite
-- Euler-product identity on factoredNumbers, not assuming global summability.
theorem weight_sum_radius (M:ℕ) (L:ℂ→ℕ→ℂ) (h0:∀z,L z 0=1) (h1:∀z,L z 1=z)
    (hL:∀ z,‖z‖≤(M:ℝ)→∀ e,‖L z e‖≤((e:ℝ)+1)^M) : ∃ K:ℝ,0≤K ∧ ∀ z,‖z‖≤(M:ℝ)→
    Summable (weight L z) ∧ (∑' n,weight L z n)≤K := by
  obtain ⟨D,hD,hlocal⟩:=local_weight_radius M L h0 h1 hL
  let K:=Real.exp (D*(∑' n:ℕ,(n:ℝ)^(-(3/2):ℝ)))
  have hps:Summable (fun n:ℕ=>(n:ℝ)^(-(3/2):ℝ)):=(Real.summable_nat_rpow).mpr (by norm_num)
  refine ⟨K,(Real.exp_pos _).le,?_⟩; intro z hz
  let w:=weight L z
  have hf0 : w 0=0:=weight_zero L z
  have hf1 : w 1=1:=weight_one L z
  have hfm : ∀ {m n:ℕ},m.Coprime n→ w (m*n)=w m*w n := fun {_ _} h=>weight_mul L z h
  have hfn (n:ℕ):0≤w n:=weight_nonneg L z n
  have hs (p:ℕ) (hp:p.Prime):Summable (fun e:ℕ=>‖w (p^e)‖):=by simpa only [Real.norm_eq_abs,abs_of_nonneg (hfn _)] using (hlocal z hz p hp).1
  have H (N:ℕ):∑ n∈range N,w n≤K:=by
    let s:=range N
    obtain ⟨Hsum,Hprod⟩:=EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1 hfm (fun {p} hp=>hs p hp) s
    let T:Finset ℕ:=s.erase 0
    have hT (n:T):n.val∈Nat.factoredNumbers s:=by
      apply Nat.mem_factoredNumbers_of_primeFactors_subset (Finset.ne_of_mem_erase n.2)
      intro p hp; exact mem_range.mpr ((Nat.le_of_mem_primeFactors hp).trans_lt (mem_range.mp (mem_of_mem_erase n.2)))
    let emb : T ↪ Nat.factoredNumbers s:=⟨fun n=>⟨n.val,hT n⟩,fun a b h=>Subtype.ext (congrArg (fun x:Nat.factoredNumbers s=>x.val) h)⟩
    have he:∑ n∈s,w n=∑ n∈T,w n:=by
      by_cases h:0∈s
      · have HH:=sum_erase_add s w h; rw [hf0,add_zero] at HH; exact HH.symm
      · simp [T,erase_eq_of_notMem h]
    have hsumlead:∑ n∈T,w n ≤ ∑' n:Nat.factoredNumbers s,w n:=by
      rw [←sum_attach T]
      calc
        _=∑ n∈T.attach.map emb,w n:=by rw [sum_map]; rfl
        _≤_:=Hprod.summable.sum_le_tsum _ (fun n _=>hfn n.val)
    rw [show range N=s from rfl,he]; refine hsumlead.trans ?_
    rw [Hprod.tsum_eq]
    calc
      _≤∏ p∈s.filter Nat.Prime,(1+D*(p:ℝ)^(-(3/2):ℝ)):=by
        apply prod_le_prod (fun p hp=>tsum_nonneg (fun e=>hfn _)) (fun p hp=>(hlocal z hz p (mem_filter.mp hp).2).2)
      _≤∏ p∈s.filter Nat.Prime,Real.exp (D*(p:ℝ)^(-(3/2):ℝ)):=by
        apply prod_le_prod (fun p hp=>by positivity) (fun p hp=>by linarith [Real.add_one_le_exp (D*(p:ℝ)^(-(3/2):ℝ))])
      _=Real.exp (D*∑ p∈s.filter Nat.Prime,(p:ℝ)^(-(3/2):ℝ)):=by rw [←Real.exp_sum,Finset.mul_sum]
      _≤K:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hps.sum_le_tsum _ (fun _ _=>by positivity)) hD)
  exact ⟨summable_of_sum_range_le hfn H,Real.tsum_le_of_sum_range_le hfn H⟩
end DivisorMode
