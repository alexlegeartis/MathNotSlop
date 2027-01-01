import Cuts
import Compact
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

/-- Topological endpoint: not interior to any embedded arc. -/
def arcEndpoint (p : D) : Prop :=
  ∀ (e : Ht→D), Continuous e → Function.Injective e →
    ∀ t : Ht, (0:Ht)<t → t<1 → e t≠p

lemma height_one_meet {p x : D} (hp : height p=1) (hne : x≠p) : meetD p x<1 := by
  have H := meetD_left p x
  rw [hp] at H
  rcases lt_or_eq_of_le H with h|h
  · exact h
  · have H' := dist_pos.mpr (Ne.symm hne)
    rw [dist_meetD,hp,h] at H'
    linarith [height_le_one x]

lemma endpoint_one (a : Addr) : arcEndpoint (q a 1) := by
  intro e he hi t ht₀ ht₁ hpt
  have h₀ : e 0≠q a 1 := fun hh=> (ne_of_lt ht₀) (hi (hh.trans hpt.symm))
  have h₁ : e 1≠q a 1 := fun hh=> (ne_of_gt ht₁) (hi (hh.trans hpt.symm))
  have H₀ := height_one_meet (p:=q a 1) (x:=e 0) rfl h₀
  have H₁ := height_one_meet (p:=q a 1) (x:=e 1) rfl h₁
  let m := max (meetD (q a 1) (e 0)) (meetD (q a 1) (e 1))
  have hm : m<1 := max_lt H₀ H₁
  have hm₀ : 0≤m := (meetD_nonneg _ _).trans (le_max_left _ _)
  let v : Ht := ⟨(m+1)/2,by linarith,by linarith⟩
  have hv : m<(v:ℝ) := by change m<(m+1)/2; linarith
  have hv₁ : (v:ℝ)<(1:Ht).val := by change (m+1)/2<1; linarith
  have A := radial_cut a v 1 ((le_max_left _ _).trans_lt hv) hv₁
  have B := radial_cut a v 1 ((le_max_right _ _).trans_lt hv) hv₁
  let S := e '' Icc 0 t
  let T := e '' Icc t 1
  have hS : IsPreconnected S := isPreconnected_Icc.image _ he.continuousOn
  have hT : IsPreconnected T := isPreconnected_Icc.image _ he.continuousOn
  have hpS : q a 1∈S := ⟨t,⟨ht₀.le,le_rfl⟩,hpt⟩
  have hpT : q a 1∈T := ⟨t,⟨le_rfl,ht₁.le⟩,hpt⟩
  have h0S : e 0∈S := ⟨0,⟨le_rfl,ht₀.le⟩,rfl⟩
  have h1T : e 1∈T := ⟨1,⟨ht₁.le,le_rfl⟩,rfl⟩
  obtain ⟨u,hu,huv⟩ := cut_mem hS hpS h0S A.1 A.2
  obtain ⟨w,hw,hwv⟩ := cut_mem hT hpT h1T B.1 B.2
  have huw : u=w := hi (huv.trans hwv.symm)
  have hut : u=t := le_antisymm hu.2 (huw.symm ▸ hw.1)
  have heq : q a 1=q a v := hpt.symm.trans (hut ▸ huv)
  exact (ne_of_gt hv₁) (congrArg height heq)

def ends (a : Addr) : D := q a 1
lemma ends_inj : Function.Injective ends := by
  intro a b H
  funext i
  exact (q_eq_iff.mp H).2 i (h_lt_one i)
lemma ends_cont : Continuous ends := qr_cont.comp (continuous_id.prodMk continuous_const)
lemma end_range_all : range ends ⊆ {p | arcEndpoint p} := by
  rintro p ⟨a,rfl⟩
  exact endpoint_one a
lemma addr_infinite : Infinite Addr := by
  let f : ℕ→Addr := fun n i=>if n=i then 1 else 0
  have hf : Function.Injective f := by
    intro n m H
    by_contra hn
    have he := congrFun H n
    simp [f,Ne.symm hn] at he
  exact Infinite.of_injective f hf
lemma endpoints_infinite : Set.Infinite {p : D | arcEndpoint p} := by
  letI : Infinite Addr := addr_infinite
  exact (Set.infinite_range_of_injective ends_inj).mono end_range_all

/-- A finite family of embedded arcs cannot cover the model: every
topological endpoint of a finite union of arcs must be one of their
finitely many endpoint values. -/
lemma no_finite_arc_cover (n : ℕ) (f : Fin n → Ht → D)
    (hc : ∀ i,Continuous (f i)) (hi : ∀ i,Function.Injective (f i)) :
    ¬ (∀ p : D, ∃ i t,f i t=p) := by
  intro H
  let ep : Fin n × Bool → D := fun z=>if z.2 then f z.1 0 else f z.1 1
  apply endpoints_infinite
  apply (Set.finite_range ep).subset
  intro p hp
  obtain ⟨i,t,ht⟩ := H p
  have hp' : arcEndpoint p := hp
  by_cases h0 : t=0
  · exact ⟨(i,true),by simpa [ep,h0] using ht⟩
  by_cases h1 : t=1
  · exact ⟨(i,false),by simpa [ep,h1] using ht⟩
  exact False.elim (hp' (f i) (hc i) (hi i) t
    (lt_of_le_of_ne (show (0:Ht)≤t from t.2.1) (Ne.symm h0))
    (lt_of_le_of_ne (show t≤(1:Ht) from t.2.2) h1) ht)

#print axioms no_finite_arc_cover
#print axioms endpoint_one
#print axioms endpoints_infinite
end
end ISMean
