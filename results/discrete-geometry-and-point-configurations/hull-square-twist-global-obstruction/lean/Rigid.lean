import PlanarityVertices

namespace SquareTwist

/-- An affine Euclidean map on the original real plane. -/
structure Affine where
  xx : ℝ
  xy : ℝ
  yx : ℝ
  yy : ℝ
  tx : ℝ
  ty : ℝ

def Affine.eval (f : Affine) (p : P) : P :=
  (f.xx*p.1+f.xy*p.2+f.tx,f.yx*p.1+f.yy*p.2+f.ty)
def Affine.det (f : Affine) : ℝ := f.xx*f.yy-f.xy*f.yx
def Affine.comp (f g : Affine) : Affine :=
  ⟨f.xx*g.xx+f.xy*g.yx, f.xx*g.xy+f.xy*g.yy,
   f.yx*g.xx+f.yy*g.yx, f.yx*g.xy+f.yy*g.yy,
   f.xx*g.tx+f.xy*g.ty+f.tx, f.yx*g.tx+f.yy*g.ty+f.ty⟩
def Affine.id : Affine := ⟨1,0,0,1,0,0⟩

def dotDiff (a b p : P) : ℝ := (b.1-a.1)*(p.1-a.1)+(b.2-a.2)*(p.2-a.2)

/-- The dot-preserving form of the usual rigid transformation condition. It is
equivalent to an orthogonal linear part, by polarization of squared distances. -/
def Rigid (f : Affine) : Prop := ∀ a b p : P, dotDiff (f.eval a) (f.eval b) (f.eval p)=dotDiff a b p

lemma Affine.eval_comp (f g : Affine) (p : P) : (f.comp g).eval p=f.eval (g.eval p) := by
  apply Prod.ext <;> simp [Affine.comp,Affine.eval] <;> ring
lemma Affine.det_comp (f g : Affine) : (f.comp g).det=f.det*g.det := by
  unfold Affine.det Affine.comp; simp; ring
@[simp] lemma Affine.eval_id (p : P) : Affine.id.eval p=p := by simp [Affine.id,Affine.eval]

lemma Affine.eval_mix (f : Affine) (a b : P) (t : ℝ) : f.eval (mix a b t)=mix (f.eval a) (f.eval b) t := by
  apply Prod.ext <;> simp [Affine.eval,mix] <;> ring

lemma Affine.cross_map (f : Affine) (a b p : P) : cross (f.eval a) (f.eval b) (f.eval p)=f.det*cross a b p := by
  unfold cross Affine.eval Affine.det; simp; ring

lemma Rigid.comp {f g : Affine} (hf : Rigid f) (hg : Rigid g) : Rigid (f.comp g) := by
  intro a b p; simp only [Affine.eval_comp]; rw [hf (g.eval a) (g.eval b) (g.eval p),hg a b p]

lemma pair_sq_pos {a b : P} (hne : a≠b) : 0<(b.1-a.1)^2+(b.2-a.2)^2 := by
  by_cases hx : a.1=b.1
  · have hy : a.2≠b.2 := fun hh=>hne (Prod.ext hx hh)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.symm))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun hh=>hx hh.symm))) (sq_nonneg _)

lemma Rigid.eval_injective {f : Affine} (hf : Rigid f) : Function.Injective f.eval := by
  intro a b he
  by_contra hn
  have hp := pair_sq_pos hn
  have h := hf a b b
  rw [←he] at h
  simp [dotDiff] at h
  nlinarith only [h,hp]

lemma Rigid.det_sq_eq_one {f : Affine} (hf : Rigid f) : f.det^2=1 := by
  have h11 := hf (0,0) (1,0) (1,0)
  have h22 := hf (0,0) (0,1) (0,1)
  have h12 := hf (0,0) (1,0) (0,1)
  simp [dotDiff,Affine.eval] at h11 h22 h12
  have he : f.det^2 = (f.xx*f.xx+f.yx*f.yx)*(f.xy*f.xy+f.yy*f.yy)-(f.xx*f.xy+f.yx*f.yy)^2 := by
    unfold Affine.det; ring
  rw [he,h11,h22,h12]; norm_num

lemma Rigid.det_ne_zero {f : Affine} (hf : Rigid f) : f.det≠0 := by
  intro h; have hsq := hf.det_sq_eq_one; rw [h] at hsq; norm_num at hsq

/-- In coordinates along a nonzero segment, dot product and determinant fully
recover the point; hence two rigid maps agreeing on its endpoints and on
orientation must be identical. -/
lemma dot_cross_unique {a b x y : P} (hne : a≠b)
    (hd : dotDiff a b x=dotDiff a b y) (hc : cross a b x=cross a b y) : x=y := by
  have hp := pair_sq_pos hne
  have hz1 : ((b.1-a.1)^2+(b.2-a.2)^2)*(x.1-y.1)=0 := by
    calc
      _ = (b.1-a.1)*(dotDiff a b x-dotDiff a b y) - (b.2-a.2)*(cross a b x-cross a b y) := by unfold dotDiff cross; ring
      _ = 0 := by rw [hd,hc]; ring
  have hz2 : ((b.1-a.1)^2+(b.2-a.2)^2)*(x.2-y.2)=0 := by
    calc
      _ = (b.2-a.2)*(dotDiff a b x-dotDiff a b y) + (b.1-a.1)*(cross a b x-cross a b y) := by unfold dotDiff cross; ring
      _ = 0 := by rw [hd,hc]; ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left hp.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_left hp.ne'))

theorem rigid_unique_same_orientation {f g : Affine} (hf : Rigid f) (hg : Rigid g) {a b : P}
    (hne : a≠b) (ha : f.eval a=g.eval a) (hb : f.eval b=g.eval b) (hdet : f.det=g.det) :
    ∀ p, f.eval p=g.eval p := by
  intro p
  have hn : f.eval a≠f.eval b := fun he=>hne (hf.eval_injective he)
  apply dot_cross_unique hn
  · rw [hf a b p,ha,hb,hg a b p]
  · rw [Affine.cross_map,ha,hb,Affine.cross_map,hdet]

/-- Two fully folded adjacent rigid faces are forced to differ by reflection
in the original crease. The reflection is specified by a rigid map fixing the
two distinct endpoints and reversing orientation; no layer assumptions enter. -/
theorem forced_reflection {f g r : Affine} (hf : Rigid f) (hg : Rigid g) (hr : Rigid r) {a b : P}
    (hne : a≠b) (ha : f.eval a=g.eval a) (hb : f.eval b=g.eval b)
    (hopp : g.det= -f.det) (hra : r.eval a=a) (hrb : r.eval b=b) (hrdet : r.det= -1) :
    ∀ p, g.eval p=f.eval (r.eval p) := by
  have h : ∀ p, g.eval p=(f.comp r).eval p := by
    apply rigid_unique_same_orientation hg (hf.comp hr) hne
    · rw [Affine.eval_comp,hra,ha]
    · rw [Affine.eval_comp,hrb,hb]
    · rw [Affine.det_comp,hrdet,hopp]; ring
  intro p; rw [h,Affine.eval_comp]

end SquareTwist
