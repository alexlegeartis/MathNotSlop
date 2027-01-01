import Core
noncomputable section
namespace Wichiramala

def diff (x y:Pt):Pt := (x.1-y.1,x.2-y.2)
def sqdist (x y:Pt):ℝ := (x.1-y.1)^2+(x.2-y.2)^2
def dot (x y:Pt):ℝ := x.1*y.1+x.2*y.2
def det (x y:Pt):ℝ := x.1*y.2-x.2*y.1
def EucIso (f:Pt→Pt):Prop := ∀ x y,sqdist (f x) (f y)=sqdist x y

lemma orthog_sign (e g:Pt) (he:Unit e) (hg:Unit g) (ho:dot e g=0):
    g=(-e.2,e.1)∨g=(e.2,-e.1):=by
  have hd : (det e g)^2=1:=by
    calc
      _ = (e.1^2+e.2^2)*(g.1^2+g.2^2)-(dot e g)^2 := by unfold det dot; ring
      _ = 1 := by rw [show e.1^2+e.2^2=1 from he,show g.1^2+g.2^2=1 from hg,ho]; norm_num
  have h1:g.1=dot e g*e.1-det e g*e.2:=by
    calc
      _ = (e.1^2+e.2^2)*g.1 := by rw [show e.1^2+e.2^2=1 from he,one_mul]
      _ = _ := by unfold dot det; ring
  have h2:g.2=dot e g*e.2+det e g*e.1:=by
    calc
      _ = (e.1^2+e.2^2)*g.2 := by rw [show e.1^2+e.2^2=1 from he,one_mul]
      _ = _ := by unfold dot det; ring
  have hh:det e g=1∨det e g= -1:=sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hd : (det e g)^2=(1:ℝ)^2)
  rcases hh with hh|hh
  · left; apply Prod.ext
    · simpa [ho,hh] using h1
    · simpa [ho,hh] using h2
  · right; apply Prod.ext
    · simpa [ho,hh] using h1
    · simpa [ho,hh] using h2

lemma orthog_reconstruct (e g w:Pt) (he:Unit e) (hs:g=(-e.2,e.1)∨g=(e.2,-e.1)):
    w.1=dot e w*e.1+dot g w*g.1 ∧ w.2=dot e w*e.2+dot g w*g.2:=by
  have hE:e.1^2+e.2^2=1:=he
  have hr1:e.1^2+g.1^2=1:=by rcases hs with H|H <;> rw [H] <;> simp <;> linarith
  have hr2:e.2^2+g.2^2=1:=by rcases hs with H|H <;> rw [H] <;> simp <;> linarith
  have hcross:e.1*e.2+g.1*g.2=0:=by rcases hs with H|H <;> rw [H] <;> simp <;> ring
  constructor
  · calc
      _ = (e.1^2+g.1^2)*w.1+(e.1*e.2+g.1*g.2)*w.2 := by rw [hr1,hcross]; ring
      _ = _ := by unfold dot; ring
  · calc
      _ = (e.2^2+g.2^2)*w.2+(e.1*e.2+g.1*g.2)*w.1 := by rw [hr2,hcross]; ring
      _ = _ := by unfold dot; ring

-- No affinity premise: distances to the origin and two basis points
-- recover the two coordinates in the orthonormal image frame.
theorem isometry_normal_form (f:Pt→Pt) (hf:EucIso f):
    ∃ e t:Pt,Unit e∧
      ((∀ z:Pt,f z=place e t z)∨(∀ z:Pt,f z=place e t (z.1,-z.2))):=by
  let t:Pt:=f (0,0)
  let e:=diff (f (1,0)) t
  let g:=diff (f (0,1)) t
  have H1:=hf (1,0) (0,0)
  have H2:=hf (0,1) (0,0)
  have H3:=hf (1,0) (0,1)
  have he:Unit e:=by simpa [Unit,e,t,diff,sqdist] using H1
  have hg:Unit g:=by simpa [Unit,g,t,diff,sqdist] using H2
  have heq:dot e g=0:=by
    simp [e,g,t,diff,dot,sqdist] at H1 H2 H3 ⊢
    nlinarith
  have hs:=orthog_sign e g he hg heq
  have Haff:∀ z:Pt,f z=(t.1+z.1*e.1+z.2*g.1,t.2+z.1*e.2+z.2*g.2):=by
    intro z
    let w:=diff (f z) t
    have H0:=hf z (0,0)
    have Hz1:=hf z (1,0)
    have Hz2:=hf z (0,1)
    have hd1:dot e w=z.1:=by
      simp [e,w,t,diff,dot,sqdist] at H0 Hz1 H1 ⊢
      nlinarith
    have hd2:dot g w=z.2:=by
      simp [g,w,t,diff,dot,sqdist] at H0 Hz2 H2 ⊢
      nlinarith
    have ⟨hw1,hw2⟩:=orthog_reconstruct e g w he hs
    rw [hd1,hd2] at hw1 hw2
    change (f z).1-t.1=z.1*e.1+z.2*g.1 at hw1
    change (f z).2-t.2=z.1*e.2+z.2*g.2 at hw2
    apply Prod.ext <;> linarith
  refine ⟨e,t,he,?_⟩
  rcases hs with H|H
  · left; intro z; rw [Haff z,H]; apply Prod.ext <;> simp [place,rot] <;> ring
  · right; intro z; rw [Haff z,H]; apply Prod.ext <;> simp [place,rot] <;> ring

end Wichiramala
