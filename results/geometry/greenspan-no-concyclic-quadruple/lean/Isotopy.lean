import Radial
namespace Greenspan
noncomputable section
def t0 : Time := ⟨0,by norm_num⟩
def t1 : Time := ⟨1,by norm_num⟩
def F (b : ℝ) (s : Time) (p : Pt) : Pt :=
  (R b s p.1,p.2-s.val*height b p.1)
def Fi (b : ℝ) (s : Time) (p : Pt) : Pt :=
  (Ri b s p.1,p.2+s.val*height b (Ri b s p.1))
lemma F_cont {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    Continuous (fun q : Time × Pt => F b q.1 q.2) := by
  have hh : Continuous (fun q : Time × Pt => (q.1,q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc : Continuous (fun q : Time × Pt => R b q.1 q.2.1) :=
    (R_cont hb hb1).comp hh
  have ht : Continuous (fun q : Time × Pt => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hheight : Continuous (fun q : Time × Pt => height b q.2.1) :=
    (height_cont hb hb1).comp (continuous_fst.comp continuous_snd)
  unfold F
  exact hc.prodMk ((continuous_snd.comp continuous_snd).sub (ht.mul hheight))
lemma Fi_cont {b : ℝ} (hb : 0<b) (hb1 : b<1) :
    Continuous (fun q : Time × Pt => Fi b q.1 q.2) := by
  have hh : Continuous (fun q : Time × Pt => (q.1,q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc : Continuous (fun q : Time × Pt => Ri b q.1 q.2.1) :=
    (Ri_cont hb hb1).comp hh
  have ht : Continuous (fun q : Time × Pt => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  unfold Fi
  exact hc.prodMk ((continuous_snd.comp continuous_snd).add (ht.mul ((height_cont hb hb1).comp hc)))
lemma F_Fi {b : ℝ} (hb : 0<b) (hb1 : b<1) (s : Time) (p : Pt) :
    F b s (Fi b s p)=p := by
  apply Prod.ext
  · exact R_Ri hb hb1 s p.1
  · simp [F,Fi]
lemma Fi_F {b : ℝ} (hb : 0<b) (hb1 : b<1) (s : Time) (p : Pt) :
    Fi b s (F b s p)=p := by
  apply Prod.ext
  · exact Ri_R hb hb1 s p.1
  · simp [F,Fi,Ri_R hb hb1]
lemma F0 (b : ℝ) (p : Pt) : F b t0 p = p := by
  simp [F,R,scale,t0]
lemma F1 {b : ℝ} (hb : 0<b) (hb1 : b<1) (z : U) :
    F b t1 (curve b z)=(z.val,0) := by
  have hp := div_pos (apos hb hb1) (denpos hb hb1 z.property)
  have ha := (apos hb hb1).ne'
  have hd := (denpos hb hb1 z.property).ne'
  have hdir : dir ((G b z.val).1)=z.val := by
    change dir ((a b/den b z.val) • z.val)=z.val
    rw [dir_smul hp,dir_unit z.property]
  have hr := planar_norm hb hb1 z.property
  apply Prod.ext
  · change R b t1 ((G b z.val).1)=z.val
    simp only [R,scale,t1,sub_self,one_mul,zero_add,k,hdir]
    change (den b z.val/a b) • ((a b/den b z.val) • z.val)=z.val
    rw [smul_smul]
    have hh : den b z.val/a b*(a b/den b z.val)=1 := by field_simp
    rw [hh,one_smul]
  · change (G b z.val).2- t1.val*height b ((G b z.val).1)=0
    simp only [t1,one_mul,height,hdir,hr]
    change b*(z.val^2).im/den b z.val-(b/a b)*(a b/den b z.val)*(z.val^2).im=0
    field_simp
    <;> ring
def Unknotted (f : U → Pt) : Prop :=
  ∃ A B : Time → Pt → Pt,
    Continuous (fun q : Time × Pt => A q.1 q.2) ∧
    Continuous (fun q : Time × Pt => B q.1 q.2) ∧
    (∀ s p, A s (B s p)=p ∧ B s (A s p)=p) ∧
    (∀ p, A t0 p=p) ∧ ∀ z, A t1 (f z)=(z.val,0)
lemma unknotted {b : ℝ} (hb : 0<b) (hb1 : b<1) : Unknotted (curve b) :=
  ⟨F b,Fi b,F_cont hb hb1,Fi_cont hb hb1,
    fun s p => ⟨F_Fi hb hb1 s p,Fi_F hb hb1 s p⟩,F0 b,F1 hb hb1⟩
end
end Greenspan
