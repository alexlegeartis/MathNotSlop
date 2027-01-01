import Tree

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def clip {d:ℕ} (P:ℕ→Law d) (m:ℕ) (n:ℕ):Law d:=P (min n m)
lemma clip_eq {d:ℕ} {P:ℕ→Law d} {m n:ℕ} (h:n≤m):clip P m n=P n:=by simp [clip,min_eq_left h]
lemma clip_bound {d:ℕ} (P:ℕ→Law d) (m:ℕ):∃ M:ℝ,0≤M ∧ ∀ n,second (clip P m n)≤M:=by
  refine ⟨∑ j∈range (m+1),second (P j),sum_nonneg (fun _ _=>second_nonneg _),?_⟩
  intro n; exact single_le_sum (fun _ _=>second_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (min_le_right n m)))
lemma sizes_le (m:ℕ) (r:RootSpace) (i:ℕ):sizes m r i≤m:=count_le ..
lemma kernel_clip {d:ℕ} (P:ℕ→Law d) (m:ℕ):kernelOf (clip P m) (sizes m)=kernelOf P (sizes m):=by
  funext r i; unfold kernelOf; rw [clip_eq (sizes_le ..)]
lemma affine_clip {d:ℕ} {μ:Measure RootSpace} {b:RootSpace→E d} {P:ℕ→Law d} {Q:Law d} {m:ℕ}:
    AffineRep μ (A m) b P (sizes m) Q ↔ AffineRep μ (A m) b (clip P m) (sizes m) Q:=by
  unfold AffineRep; rw [kernel_clip]

lemma sum_coord {d:ℕ} (s:Finset ℕ) (f:ℕ→E d) (i:Fin d): (∑ j∈s,f j) i=∑ j∈s,f j i:=by
  classical
  induction s using Finset.induction_on with
  | empty=>rfl
  | @insert j s hj ih=>rw [sum_insert hj,sum_insert hj,PiLp.add_apply,ih]

-- Deterministic raw decomposition becomes the *exact* centered affine
-- recursion.  A nonempty child has size >0, so no division-by-zero issue.
lemma normalize_toll (a:ℝ) (m:ℕ) (w:RootSpace×(ℕ→E 2)):
    centeredMap a (m+1) (rawCombine m w)=finiteSum (A m) id (occupied (J w.1) m) (rawCenterChild a m w)+Bn (ell a) m w.1:=by
  let s:=occupied (J w.1) m
  let n:ℝ:=(m:ℝ)+1
  have hn:0<n:=by unfold n; positivity
  have H (i:ℕ) (hi:i∈s):0<(sizes m w.1 i:ℝ):=by exact_mod_cast (count_pos_iff ..).mpr hi
  have hcount:∑ i∈s,(sizes m w.1 i:ℝ)=m:=by unfold sizes s; rw [←Nat.cast_sum,count_sum]
  have Hy (i:ℕ) (hi:i∈s):A m w.1 i*(centeredMap a (sizes m w.1 i) (w.2 i) 0)=((w.2 i) 0-(w.2 i) 1/2)/n:=by
    unfold A weight centeredMap sizes; rw [vec2_apply0]; change (sizes m w.1 i:ℝ)/n*(((w.2 i) 0-(w.2 i) 1/2)/(sizes m w.1 i:ℝ))=_
    field_simp [(H i hi).ne',hn.ne'] <;> (try rfl) <;> ring
  have Hw (i:ℕ) (hi:i∈s):A m w.1 i*(centeredMap a (sizes m w.1 i) (w.2 i) 1)=((w.2 i) 1-ell a (sizes m w.1 i))/n:=by
    unfold A weight centeredMap sizes; rw [vec2_apply1]; change (sizes m w.1 i:ℝ)/n*(((w.2 i) 1-ell a (sizes m w.1 i))/(sizes m w.1 i:ℝ))=_
    field_simp [(H i hi).ne',hn.ne'] <;> (try rfl) <;> ring
  ext i; fin_cases i
  all_goals simp only [show (⟨0, by decide⟩:Fin 2)=0 from rfl,show (⟨1,by decide⟩:Fin 2)=1 from rfl]
  · unfold centeredMap rawCombine Bn finiteSum rawCenterChild
    simp only [vec2_apply0,vec2_apply1,PiLp.add_apply,sum_coord,PiLp.smul_apply,smul_eq_mul,id_eq,Nat.cast_succ]
    change ((rank m (U w.1):ℝ)+(∑ i∈s,(w.2 i) 0)-((m:ℝ)+(∑ i∈s,(w.2 i) 1))/2)/n =
      (∑ i∈s,A m w.1 i*(centeredMap a (sizes m w.1 i) (w.2 i) 0))+tollY m (U w.1)
    rw [sum_congr rfl Hy,←sum_div,sum_sub_distrib,←sum_div]; unfold tollY n; ring
  · unfold centeredMap rawCombine Bn finiteSum rawCenterChild
    simp only [vec2_apply0,vec2_apply1,PiLp.add_apply,sum_coord,PiLp.smul_apply,smul_eq_mul,id_eq,Nat.cast_succ]
    change ((m:ℝ)+(∑ i∈s,(w.2 i) 1)-ell a (m+1))/n =
      (∑ i∈s,A m w.1 i*(centeredMap a (sizes m w.1 i) (w.2 i) 1))+tollW (J w.1) m (ell a)
    rw [sum_congr rfl Hw,←sum_div,sum_sub_distrib]; unfold tollW n sizes s; ring

lemma finiteSum_eventual {d:ℕ} (m:ℕ) (w:RootSpace×(ℕ→E d)):
    Tendsto (fun n=>finiteSum (A m) id (range n) w) atTop (𝓝 (finiteSum (A m) id (occupied (J w.1) m) w)):=by
  obtain ⟨N,hN⟩:=exists_nat_subset_range (occupied (J w.1) m)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold finiteSum; apply sum_subset (hN.trans (range_mono hn)); intro i _ hi
  rw [show A m w.1 i=0 from weight_zero hi,zero_smul]

lemma rawCenterChild_meas (a:ℝ) (m:ℕ):Measurable (rawCenterChild a m):=measurable_fst.prodMk (measurable_pi_lambda _ (rawChild_meas a m))

-- Formalized bridge from the known finite-time raw split law, with fresh
-- insertion-independent labels, to the actual normalized law recursion.
theorem normalized_rec (tf:TreeFacts) (of:ObservationFacts) (pf:ProductFacts) (lf:L2Facts)
    {a:ℝ} (ha:admissible a) (R:RootData a) {P:ℕ→Law 2} (hP:∀ n,(P n).μ=normalizedPA a n) (m:ℕ)
    (hb:L2OK R.μ (Bn (ell a) m)) : AffineRep R.μ (A m) (Bn (ell a) m) P (sizes m) (P (m+1)):=by
  obtain ⟨joint,hj,hrawm,hraw⟩:=tf.raw_split a ha R m
  let joint':=Measure.map (rawCenterChild a m) joint
  have hj':CondProduct R.μ (kernelOf P (sizes m)) joint':=by
    have H:=of.project_dep R.μ (rawKernel a m) joint hj (fun r i=>centeredMap a (sizes m r i)) (rawChild_meas a m)
    have he:(fun r i=>Measure.map (centeredMap a (sizes m r i)) (rawKernel a m r i))=kernelOf P (sizes m):=by funext r i; exact (hP _).symm
    rwa [he] at H
  obtain ⟨M,hM,hPbound⟩:=clip_bound P m
  have hjc:CondProduct R.μ (kernelOf (clip P m) (sizes m)) joint':=by rwa [kernel_clip]
  obtain ⟨S,hS,_,_⟩:=series_exists pf lf hjc (coeff_A R m) (childOK_id _ _ (meas_sizes m) hM hPbound)
  have hfinite:S=ᵐ[joint'] (fun w=>finiteSum (A m) id (occupied (J w.1) m) w):=of.ae_limit joint' hj'.1 _ S _ hS (Eventually.of_forall (finiteSum_eventual m))
  refine ⟨joint',hj',S,hS,?_⟩
  have he:∀ᵐ w ∂joint,S (rawCenterChild a m w)=finiteSum (A m) id (occupied (J w.1) m) (rawCenterChild a m w):=ae_of_ae_map (rawCenterChild_meas a m).aemeasurable hfinite
  have hroot:Measure.map Prod.fst joint'=R.μ:=hj'.2.1
  have hb':L2OK joint' (fun w=>Bn (ell a) m w.1):=pf.pullback_ok joint' Prod.fst measurable_fst (Bn (ell a) m) (by rwa [hroot])
  have hm':AEMeasurable (fun w=>S w+Bn (ell a) m w.1) joint':=(hS.1.1.add hb'.1)
  rw [hP (m+1)]; unfold normalizedPA; rw [hraw]
  have compRaw:Measure.map (centeredMap a (m+1)) (Measure.map (rawCombine m) joint)=Measure.map (centeredMap a (m+1)∘rawCombine m) joint:=by
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_centeredMap a (m+1)).aemeasurable hrawm)
  rw [compRaw]
  have heq:(centeredMap a (m+1)∘rawCombine m)=ᵐ[joint] ((fun w=>S w+Bn (ell a) m w.1)∘rawCenterChild a m):=by
    filter_upwards [he] with w hw
    change centeredMap a (m+1) (rawCombine m w)=S (rawCenterChild a m w)+Bn (ell a) m w.1
    rw [hw]; exact normalize_toll a m w
  rw [Measure.map_congr heq,pf.map_comp_ae (rawCenterChild_meas a m) hm']
end SplitLimit
