import GH
import Mathlib.Topology.MetricSpace.Lipschitz
noncomputable section
open Finset Set Function Filter
open scoped Topology
namespace BCZ

def fromFinite {α:Type*} [Fintype α] [Nonempty α] (D:PD α) : GH := mkGH (Code.ofFinite D)

def Corr.relabel {α β γ δ:Type*} (R:Corr α β) (e:α≃γ) (f:β≃δ) : Corr γ δ where
  rel := R.rel.map (e.prodCongr f).toEmbedding
  left c := by
    obtain ⟨b,hb⟩ := R.left (e.symm c)
    exact ⟨f b,Finset.mem_map.mpr ⟨(e.symm c,b),hb,by simp⟩⟩
  right d := by
    obtain ⟨a,ha⟩ := R.right (f.symm d)
    exact ⟨e a,Finset.mem_map.mpr ⟨(a,f.symm d),ha,by simp⟩⟩

theorem Corr.relabel_mem {α β γ δ:Type*} (R:Corr α β) (e:α≃γ) (f:β≃δ) (c:γ) (d:δ) :
    (c,d)∈(R.relabel e f).rel↔(e.symm c,f.symm d)∈R.rel := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_map.mp h
    have H := (e.prodCongr f).symm_apply_apply p
    have H' : (e.prodCongr f) p=(c,d) := he
    rw [H'] at H
    change (e.prodCongr f).symm (c,d) ∈ R.rel
    rw [H]; exact hp
  · intro h
    exact Finset.mem_map.mpr ⟨(e.symm c,f.symm d),h,by simp⟩

theorem fromFinite_corr_le {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (D:PD α) (E:PD β) (R:Corr α β) :
    dist (fromFinite D) (fromFinite E)≤R.distortion D E/2 := by
  unfold fromFinite; rw [mkGH_dist]
  let e := Code.equivOfFinite D
  let f := Code.equivOfFinite E
  have H := rawGH_le (X:=Code.ofFinite D) (Y:=Code.ofFinite E) (R.relabel e f)
  apply H.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Corr.dis_le_iff.mpr
  intro c d c' d' hc hd
  have H' := Corr.dis_le_iff.mp (show R.distortion D E≤R.distortion D E from le_rfl) _ _ _ _
    ((Corr.relabel_mem _ _ _ _ _).mp hc) ((Corr.relabel_mem _ _ _ _ _).mp hd)
  exact H'

theorem fromFinite_eq_code (X:Code) : fromFinite X.D=mkGH X := by
  unfold fromFinite
  apply (mkGH_eq_iff _ _).mpr
  let f := (Code.equivOfFinite X.D).symm
  refine ⟨Corr.graph f f.surjective,?_⟩
  apply le_antisymm _ (Corr.dis_nonneg _ _ _)
  apply Corr.dis_graph_le
  intro x y
  change |X.D.d (f x) (f y)-X.D.d (f x) (f y)|≤0
  simp

theorem fromFinite_equiv {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (D:PD α) (E:PD β) (e:α≃β) (he:∀ a a',E.d (e a) (e a')=D.d a a') :
    fromFinite D=fromFinite E := by
  apply dist_le_zero.mp
  have H := fromFinite_corr_le D E (Corr.graph e e.surjective)
  have H' : (Corr.graph e e.surjective).distortion D E≤0 := Corr.dis_graph_le D E e e.surjective 0 (fun _ _=>by rw [he,sub_self,abs_zero])
  linarith

theorem fromFinite_surj {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (D:PD α) (E:PD β) (f:α→β) (hf:Surjective f) (he:∀ a a',E.d (f a) (f a')=D.d a a') :
    fromFinite D=fromFinite E := by
  apply dist_le_zero.mp
  have H := fromFinite_corr_le D E (Corr.graph f hf)
  have H' : (Corr.graph f hf).distortion D E≤0 := Corr.dis_graph_le D E f hf 0 (fun _ _=>by rw [he,sub_self,abs_zero])
  linarith

def Corr.product {α β γ δ:Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (R:Corr α β) (S:Corr γ δ) : Corr (α×γ) (β×δ) := by
  classical
  refine ⟨Finset.univ.filter (fun p:(α×γ)×(β×δ)=>(p.1.1,p.2.1)∈R.rel∧(p.1.2,p.2.2)∈S.rel),?_,?_⟩
  · intro p
    obtain ⟨b,hb⟩ := R.left p.1
    obtain ⟨d,hd⟩ := S.left p.2
    exact ⟨(b,d),Finset.mem_filter.mpr ⟨mem_univ _,hb,hd⟩⟩
  · intro p
    obtain ⟨a,ha⟩ := R.right p.1
    obtain ⟨c,hc⟩ := S.right p.2
    exact ⟨(a,c),Finset.mem_filter.mpr ⟨mem_univ _,ha,hc⟩⟩

theorem Corr.mem_product {α β γ δ:Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (R:Corr α β) (S:Corr γ δ) (a:α) (b:β) (c:γ) (d:δ) :
    ((a,c),(b,d))∈(R.product S).rel↔(a,b)∈R.rel∧(c,d)∈S.rel := by
  classical
  unfold Corr.product
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem Corr.dis_product {α β γ δ:Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Nonempty α] [Nonempty γ]
    (D:PD α) (E:PD β) (F:PD γ) (G:PD δ) (R:Corr α β) (S:Corr γ δ) :
    (R.product S).distortion (D.sumProd F) (E.sumProd G)≤R.distortion D E+S.distortion F G := by
  apply Corr.dis_le_iff.mpr
  rintro ⟨a,c⟩ ⟨b,d⟩ ⟨a',c'⟩ ⟨b',d'⟩ hp hq
  obtain ⟨hp1,hp2⟩ := (Corr.mem_product R S a b c d).mp hp
  obtain ⟨hq1,hq2⟩ := (Corr.mem_product R S a' b' c' d').mp hq
  have h1 := Corr.dis_le_iff.mp (show R.distortion D E≤R.distortion D E from le_rfl) _ _ _ _ hp1 hq1
  have h2 := Corr.dis_le_iff.mp (show S.distortion F G≤S.distortion F G from le_rfl) _ _ _ _ hp2 hq2
  simp only [PD.sumProd_dist]
  have he : D.d a a'+F.d c c'-(E.d b b'+G.d d d')=(D.d a a'-E.d b b')+(F.d c c'-G.d d d') := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

def ghProd (x y:GH) : GH := fromFinite ((Rep x).D.sumProd (Rep y).D)

theorem ghProd_mk (X Y:Code) : ghProd (mkGH X) (mkGH Y)=fromFinite (X.D.sumProd Y.D) := by
  unfold ghProd
  obtain ⟨R,hr⟩ := (mkGH_eq_iff (Rep (mkGH X)) X).mp (mkGH_Rep _)
  obtain ⟨S,hs⟩ := (mkGH_eq_iff (Rep (mkGH Y)) Y).mp (mkGH_Rep _)
  apply dist_le_zero.mp
  have H := fromFinite_corr_le ((Rep (mkGH X)).D.sumProd (Rep (mkGH Y)).D) (X.D.sumProd Y.D) (R.product S)
  have H' := Corr.dis_product (Rep (mkGH X)).D X.D (Rep (mkGH Y)).D Y.D R S
  linarith

theorem ghProd_bound (x x' y y':GH) :
    dist (ghProd x y) (ghProd x' y')≤dist x x'+dist y y' := by
  obtain ⟨R,hr⟩ := rawGH_minimum (Rep x) (Rep x')
  obtain ⟨S,hs⟩ := rawGH_minimum (Rep y) (Rep y')
  have he : rawGH (Rep x) (Rep x')=dist x x' := by rw [← mkGH_dist,mkGH_Rep,mkGH_Rep]
  have he' : rawGH (Rep y) (Rep y')=dist y y' := by rw [← mkGH_dist,mkGH_Rep,mkGH_Rep]
  unfold ghProd
  have H := fromFinite_corr_le ((Rep x).D.sumProd (Rep y).D) ((Rep x').D.sumProd (Rep y').D) (R.product S)
  have H' := Corr.dis_product (Rep x).D (Rep x').D (Rep y).D (Rep y').D R S
  linarith

theorem ghProd_continuous : Continuous (fun p:GH×GH=>ghProd p.1 p.2) := by
  apply LipschitzWith.continuous (K:=2)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq]
  have H := ghProd_bound p.1 q.1 p.2 q.2
  have H1 := le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have H2 := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  norm_num; linarith

def oneGH : GH := mkGH point

theorem ghProd_one (x:GH) : ghProd x oneGH=x := by
  rw [← mkGH_Rep x]
  unfold oneGH
  rw [ghProd_mk,← fromFinite_eq_code]
  apply fromFinite_surj _ _ Prod.fst
  · intro a; exact ⟨(a,0),rfl⟩
  · intro a b; change _ = (Rep x).D.d a.1 b.1 + 0; rw [add_zero]

theorem ghProd_one_left (x:GH) : ghProd oneGH x=x := by
  rw [← mkGH_Rep x]
  unfold oneGH
  rw [ghProd_mk,← fromFinite_eq_code]
  apply fromFinite_surj _ _ Prod.snd
  · intro a; exact ⟨(0,a),rfl⟩
  · intro a b; change _ = 0 + (Rep x).D.d a.2 b.2; rw [zero_add]

-- Scale a finite metric array; exact invariance on zero-distance classes.
def ghScale (s:ℝ) (hs:0≤s) (x:GH) : GH := mkGH ((Rep x).scale s hs)

theorem Corr.dis_scale_le {α β:Type*} [Nonempty α] (D:PD α) (E:PD β) (R:Corr α β)
    (s:ℝ) (hs:0≤s) :
    R.distortion (D.scale s hs) (E.scale s hs)≤s*R.distortion D E := by
  apply Corr.dis_le_iff.mpr
  intro a b a' b' hp hq
  change |s*D.d a a'-s*E.d b b'|≤_
  rw [← mul_sub,abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (Corr.dis_le_iff.mp (show R.distortion D E≤R.distortion D E from le_rfl) _ _ _ _ hp hq) hs

theorem ghScale_mk (s:ℝ) (hs:0≤s) (X:Code) :
    ghScale s hs (mkGH X)=mkGH (X.scale s hs) := by
  unfold ghScale
  obtain ⟨R,hR⟩ := (mkGH_eq_iff (Rep (mkGH X)) X).mp (mkGH_Rep _)
  apply (mkGH_eq_iff _ _).mpr
  refine ⟨R,?_⟩
  apply le_antisymm _ (Corr.dis_nonneg _ _ _)
  have H := Corr.dis_scale_le (Rep (mkGH X)).D X.D R s hs
  rw [hR,mul_zero] at H
  exact H

theorem ghScale_bound (s:ℝ) (hs:0≤s) (x y:GH) :
    dist (ghScale s hs x) (ghScale s hs y)≤s*dist x y := by
  obtain ⟨R,hR⟩ := rawGH_minimum (Rep x) (Rep y)
  have he : rawGH (Rep x) (Rep y)=dist x y := by rw [← mkGH_dist,mkGH_Rep,mkGH_Rep]
  unfold ghScale; rw [mkGH_dist]
  have H := rawGH_le (X:=(Rep x).scale s hs) (Y:=(Rep y).scale s hs) R
  have H' := Corr.dis_scale_le (Rep x).D (Rep y).D R s hs
  rw [he] at hR
  change R.distortion ((Rep x).scale s hs).D ((Rep y).scale s hs).D≤s*R.distortion (Rep x).D (Rep y).D at H'
  rw [hR]
  linarith

def diamCode (X:Code) : ℝ :=
  (Finset.univ:Finset (Fin X.n×Fin X.n)).sup' Finset.univ_nonempty (fun p=>X.D.d p.1 p.2)
theorem diamCode_le (X:Code) (a b:Fin X.n) : X.D.d a b≤diamCode X :=
  Finset.le_sup' (fun p:Fin X.n×Fin X.n=>X.D.d p.1 p.2) (Finset.mem_univ (a,b))
theorem diamCode_nonneg (X:Code) : 0≤diamCode X :=
  (X.D.nonneg ⟨0,X.hn⟩ ⟨0,X.hn⟩).trans (diamCode_le X _ _)

theorem ghScale_time (x:GH) (s t:ℝ) (hs:0≤s) (ht:0≤t) :
    dist (ghScale s hs x) (ghScale t ht x)≤|s-t| * diamCode (Rep x)/2 := by
  unfold ghScale; rw [mkGH_dist]
  have H := rawGH_le (X:=(Rep x).scale s hs) (Y:=(Rep x).scale t ht) (Corr.graph id surjective_id)
  apply H.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Corr.dis_graph_le
  intro a b
  change |s*(Rep x).D.d a b-t*(Rep x).D.d a b|≤_
  rw [← sub_mul,abs_mul,abs_of_nonneg ((Rep x).D.nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (diamCode_le _ _ _) (abs_nonneg _)

theorem ghScale_zero (x:GH) : ghScale 0 (by norm_num) x=oneGH := by
  unfold ghScale oneGH
  apply (mkGH_eq_iff _ _).mpr
  let f : Fin (Rep x).n→Fin point.n := fun _=>0
  have hf : Surjective f := by intro b; exact ⟨⟨0,(Rep x).hn⟩,Subsingleton.elim _ _⟩
  refine ⟨Corr.graph f hf,?_⟩
  apply le_antisymm _ (Corr.dis_nonneg _ _ _)
  apply Corr.dis_graph_le
  intro a b
  change |0*(Rep x).D.d a b-0|≤0
  simp

theorem ghScale_one (x:GH) : ghScale 1 (by norm_num) x=x := by
  unfold ghScale
  have H : mkGH ((Rep x).scale 1 (by norm_num))=mkGH (Rep x) := by
    apply (mkGH_eq_iff _ _).mpr
    refine ⟨Corr.graph id surjective_id,?_⟩
    apply le_antisymm _ (Corr.dis_nonneg _ _ _)
    apply Corr.dis_graph_le
    intro a b
    change |1*(Rep x).D.d a b-(Rep x).D.d a b|≤0
    simp
  exact H.trans (mkGH_Rep x)

theorem ghScale_joint : Continuous (fun p:GH×{s:ℝ // 0≤s}=>ghScale p.2.val p.2.property p.1) := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  let K := p.2.val+1+diamCode (Rep p.1)/2
  have hK : 0<K := by dsimp [K]; linarith [p.2.property,diamCode_nonneg (Rep p.1)]
  refine ⟨min 1 (ε/K),lt_min one_pos (div_pos hε hK),?_⟩
  intro q hq
  rw [Prod.dist_eq] at hq
  have h1 : dist q.1 p.1<min 1 (ε/K) := (le_max_left _ _).trans_lt hq
  have h2 : |q.2.val-p.2.val|<min 1 (ε/K) := (le_max_right _ _).trans_lt hq
  have hs : q.2.val≤p.2.val+1 := by linarith [(abs_le.mp (h2.trans_le (min_le_left _ _)).le).2]
  have H := dist_triangle (ghScale q.2.val q.2.property q.1)
    (ghScale q.2.val q.2.property p.1) (ghScale p.2.val p.2.property p.1)
  have H1 := ghScale_bound q.2.val q.2.property q.1 p.1
  have H2 := ghScale_time p.1 q.2.val p.2.val q.2.property p.2.property
  have hh1 := mul_le_mul_of_nonneg_right hs (dist_nonneg (x:=q.1) (y:=p.1))
  have hh2 := mul_lt_mul_of_pos_left (h1.trans_le (min_le_right _ _))
    (show 0<p.2.val+1 by linarith [p.2.property])
  have hh3 := mul_le_mul_of_nonneg_right (h2.trans_le (min_le_right _ _)).le (diamCode_nonneg (Rep p.1))
  have he : (p.2.val+1)*(ε/K)+(ε/K)*diamCode (Rep p.1)/2=ε := by
    have Hk : K≠0 := hK.ne'
    field_simp
    dsimp [K]; ring
  change dist (ghScale q.2.val q.2.property q.1) (ghScale p.2.val p.2.property p.1)<ε
  nlinarith

end BCZ
