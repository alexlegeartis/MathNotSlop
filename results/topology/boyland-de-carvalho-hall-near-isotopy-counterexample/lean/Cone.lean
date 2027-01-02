import BaseObstruction
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Compact
namespace NearIso
open Set Filter Topology
abbrev Q := P × ℝ
noncomputable def raw (p : X × I) : Q := ((p.2.val*p.1.val.1,p.2.val*p.1.val.2),p.2.val)
noncomputable def Zset : Set Q := range raw
abbrev Z := ↥Zset
noncomputable def pack (x : X) (s : I) : Z := ⟨raw (x,s),⟨(x,s),rfl⟩⟩
noncomputable def tip : Z := pack (base t0) t0
lemma raw_cont : Continuous raw := by unfold raw; fun_prop
lemma Z_compact : IsCompact Zset := isCompact_range raw_cont
instance : CompactSpace Z := isCompact_iff_compactSpace.mp Z_compact
lemma pack_cont : Continuous (fun p : X × I => pack p.1 p.2) := raw_cont.subtype_mk _
lemma pack_surj : Function.Surjective (fun p : X × I => pack p.1 p.2) := by
  intro z
  obtain ⟨p,hp⟩ := z.property
  exact ⟨p,Subtype.ext hp⟩
lemma pack_quot : IsQuotientMap (fun p : X × I => pack p.1 p.2) :=
  pack_cont.isClosedMap.isQuotientMap pack_cont pack_surj
@[simp] lemma pack_zero (x : X) : pack x t0 = tip := by apply Subtype.ext; simp [pack,raw,tip,t0]
lemma height_bounds (q : Z) : q.val.2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
  exact s.property
noncomputable def ht (q : Z) : I := ⟨q.val.2,height_bounds q⟩
lemma ht_cont : Continuous ht := (continuous_snd.comp continuous_subtype_val).subtype_mk _
@[simp] lemma ht_pack x s : ht (pack x s) = s := rfl
noncomputable def labRaw (q : Z) : P := (q.val.1.1/q.val.2,q.val.1.2/q.val.2)
lemma labRaw_pack (x : X) (s : I) (hs : 0 < s.val) : labRaw (pack x s) = x.val := by
  ext <;> simp [labRaw,pack,raw,mul_comm,hs.ne']
lemma lab_mem (q : Z) (hq : 0 < q.val.2) : labRaw q ∈ Xset := by
  obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
  rw [labRaw_pack x s hq]
  exact x.property
noncomputable def lab (q : Z) : X := if hq : 0 < q.val.2 then ⟨labRaw q,lab_mem q hq⟩ else base t0
lemma lab_pos (q : Z) (hq : 0 < q.val.2) : (lab q).val=labRaw q := by simp [lab,hq]
lemma lab_pack (x : X) (s : I) (hs : 0 < s.val) : lab (pack x s) = x := by
  apply Subtype.ext
  rw [lab_pos _ hs,labRaw_pack _ _ hs]
lemma pack_lab (q : Z) : pack (lab q) (ht q) = q := by
  obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
  change pack (lab (pack x s)) s = pack x s
  by_cases hs : 0 < s.val
  · rw [lab_pack _ _ hs]
  · have E : s = t0 := Subtype.ext (le_antisymm (not_lt.mp hs) s.property.1)
    rw [E,pack_zero,pack_zero]
lemma labRaw_contAt (q : Z) (hq : 0 < q.val.2) : ContinuousAt labRaw q := by
  unfold labRaw
  apply ContinuousAt.prodMk
  · exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).continuousAt.div
      (continuous_snd.comp continuous_subtype_val).continuousAt hq.ne'
  · exact (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).continuousAt.div
      (continuous_snd.comp continuous_subtype_val).continuousAt hq.ne'
lemma lab_contAt (q : Z) (hq : 0 < q.val.2) : ContinuousAt lab q := by
  rw [ContinuousAt,tendsto_subtype_rng,lab_pos _ hq]
  apply Tendsto.congr' ?_ (show Tendsto labRaw (𝓝 q) (𝓝 (labRaw q)) from labRaw_contAt q hq)
  filter_upwards [(continuous_snd.comp continuous_subtype_val).continuousAt.eventually (lt_mem_nhds hq)] with y hy
  exact (lab_pos y hy).symm
lemma pack_eq {x y : X} {s t : I} (hs : 0 < s.val) (e : pack x s = pack y t) : x=y ∧ s=t := by
  have e1 := congrArg ht e
  change s=t at e1
  subst t
  have E := congrArg lab e
  rw [lab_pack _ _ hs,lab_pack _ _ hs] at E
  exact ⟨E,rfl⟩
lemma path_to_tip (x : Z) : Joined tip x := by
  obtain ⟨⟨y,s⟩,rfl⟩ := pack_surj x
  let p : I → I := fun t => ⟨t.val*s.val,⟨mul_nonneg t.property.1 s.property.1,
      (mul_le_mul_of_nonneg_right t.property.2 s.property.1).trans (by simpa using s.property.2)⟩⟩
  have hc : Continuous p := (continuous_subtype_val.mul continuous_const).subtype_mk _
  let f : I → Z := fun t => pack y (p t)
  have hf : Continuous f := pack_cont.comp (continuous_const.prodMk hc)
  refine ⟨{toContinuousMap:=⟨f,hf⟩,source' := ?_,target' := ?_}⟩
  · change pack y (p _) = tip
    rw [show p 0=t0 by apply Subtype.ext; simp [p,t0],pack_zero]
  · change pack y (p _) = pack y s
    rw [show p 1=s by apply Subtype.ext; simp [p]]
instance : PathConnectedSpace Z := ⟨⟨tip⟩,fun x y => (path_to_tip x).symm.trans (path_to_tip y)⟩
noncomputable def coneFn (g : C(X,X)) (q : Z) : Z := pack (g (lab q)) (ht q)
lemma cone_pack (g : C(X,X)) (x : X) (s : I) : coneFn g (pack x s) = pack (g x) s := by
  unfold coneFn
  rw [ht_pack]
  by_cases hs : 0 < s.val
  · rw [lab_pack _ _ hs]
  · have E : s=t0 := Subtype.ext (le_antisymm (not_lt.mp hs) s.property.1)
    rw [E,pack_zero,pack_zero]
lemma coneFn_cont (g : C(X,X)) : Continuous (coneFn g) := by
  apply pack_quot.continuous_iff.mpr
  have E : coneFn g ∘ (fun p : X × I=>pack p.1 p.2) = fun p=> pack (g p.1) p.2 := by funext p; exact cone_pack g _ _
  rw [E]
  exact pack_cont.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)
noncomputable def coneMap (g : C(X,X)) : C(Z,Z) := ⟨coneFn g,coneFn_cont g⟩
noncomputable def coneHomeo (g : X ≃ₜ X) : Z ≃ₜ Z where
  toFun := coneFn g.toContinuousMap
  invFun := coneFn g.symm.toContinuousMap
  left_inv := by
    intro q; obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
    rw [cone_pack,cone_pack]; simp
  right_inv := by
    intro q; obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
    rw [cone_pack,cone_pack]; simp
  continuous_toFun := coneFn_cont _
  continuous_invFun := coneFn_cont _
lemma cone_dist_le (g h : C(X,X)) : dist (coneMap g) (coneMap h) ≤ dist g h := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro q
  obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
  change dist (coneFn g (pack x s)) (coneFn h (pack x s)) ≤ _
  rw [cone_pack,cone_pack]
  have H := ContinuousMap.dist_apply_le_dist (f:=g) (g:=h) x
  change max (max |s.val*(g x).val.1-s.val*(h x).val.1| |s.val*(g x).val.2-s.val*(h x).val.2|) |s.val-s.val| ≤ _
  change max |(g x).val.1-(h x).val.1| |(g x).val.2-(h x).val.2| ≤ _ at H
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg s.property.1,sub_self,abs_zero]
  apply max_le (max_le ?_ ?_) dist_nonneg
  · exact ((mul_le_mul_of_nonneg_right s.property.2 (abs_nonneg _)).trans_eq (one_mul _)).trans ((le_max_left _ _).trans H)
  · exact ((mul_le_mul_of_nonneg_right s.property.2 (abs_nonneg _)).trans_eq (one_mul _)).trans ((le_max_right _ _).trans H)
lemma coneMap_cont : Continuous coneMap := (show LipschitzWith 1 coneMap from LipschitzWith.of_dist_le_mul fun x y => by simpa using cone_dist_le x y).continuous
lemma cone_near (g : C(X,X)) (hg : NearHomeo g) : NearHomeo (coneMap g) := by
  intro ε he
  obtain ⟨h,hh⟩ := hg ε he
  exact ⟨coneHomeo h,(cone_dist_le _ _).trans_lt hh⟩
end NearIso
