import SectionBase
import Even
namespace Larman
noncomputable section
lemma even_eval (A B C D E F G H I t z : ℝ)
    (hz : z^2 = 15/16-t^2-t^4) :
    (coordF (A*t+B+C*z) (D*t+E+F*z) (G*t+H+I*z) +
      coordF (A*t+B-C*z) (D*t+E-F*z) (G*t+H-I*z))/2 =
    evenP A B C D E F G H I (1/4) t := by
  unfold evenP coordF
  rw [← hz]
  ring

def Acoef (n : V) := -2*n.1*n.2.1
def Bcoef (n : V) (k : ℝ) := 2*n.1*(n.1/4+k)
def Ccoef (n : V) := -2*n.1*n.2.2.2
def Dcoef (n : V) := 1-2*n.2.1^2
def Ecoef (n : V) (k : ℝ) := 2*n.2.1*(n.1/4+k)
def Fcoef (n : V) := -2*n.2.1*n.2.2.2
def Gcoef (n : V) := -2*n.2.2.2*n.2.1
def Hcoef (n : V) (k : ℝ) := 2*n.2.2.2*(n.1/4+k)
def Icoef (n : V) := 1-2*n.2.2.2^2
lemma reflected_y {n : V} {k t z : ℝ} (h : dot n ustar=0) :
    refl n k (sec 0 t z) =
    sec (Acoef n*t+Bcoef n k+Ccoef n*z)
        (Dcoef n*t+Ecoef n k+Fcoef n*z)
        (Gcoef n*t+Hcoef n k+Icoef n*z) := by
  rw [reflected_sec h]
  apply congrArg₂ Prod.mk
  · simp [sec,Acoef,Bcoef,Ccoef]; ring
  · apply congrArg₂ Prod.mk
    · simp [sec,Dcoef,Ecoef,Fcoef]; ring
    · apply congrArg₂ Prod.mk
      · simp [sec,Acoef,Bcoef,Ccoef]; ring
      · simp [sec,Gcoef,Hcoef,Icoef]; ring
lemma mirror_even {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k) :
    ∀ t : ℝ, |t|<1/2 →
    evenP (Acoef n) (Bcoef n k) (Ccoef n) (Dcoef n) (Ecoef n k) (Fcoef n)
      (Gcoef n) (Hcoef n k) (Icoef n) (1/4) t = 0 := by
  intro t ht
  let z := Real.sqrt (WW 0 t)
  have hz : z^2=WW 0 t := Real.sq_sqrt (ww_pos_y ht).le
  have hp : z ≠ 0 := (Real.sqrt_pos.2 (ww_pos_y ht)).ne'
  have hn : (-z)^2=WW 0 t := by rw [neg_sq,hz]
  have hP := boundary_image h hz hp
  have hN := boundary_image h hn (neg_ne_zero.mpr hp)
  rw [reflected_y h.2.1] at hP hN
  have hP' : coordF (Acoef n*t+Bcoef n k+Ccoef n*z)
      (Dcoef n*t+Ecoef n k+Fcoef n*z)
      (Gcoef n*t+Hcoef n k+Icoef n*z)=0 := by rw [coordF_eq,hP,sub_self]
  have hN' : coordF (Acoef n*t+Bcoef n k-Ccoef n*z)
      (Dcoef n*t+Ecoef n k-Fcoef n*z)
      (Gcoef n*t+Hcoef n k-Icoef n*z)=0 := by
    have HN := congrArg (fun x : ℝ => x-1) hN
    rw [← coordF_eq] at HN
    simpa [sub_eq_add_neg,mul_neg] using HN
  rw [ww_y] at hz
  rw [← even_eval _ _ _ _ _ _ _ _ _ _ _ hz,hP',hN']
  norm_num

end
end Larman
