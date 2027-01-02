import Cycle
noncomputable section
namespace BL
abbrev P2 := ℝ × ℝ
variable {m : ℕ} (hm : 2≤m)
def xc (i : Fin m) : ℝ := 2*(i.val:ℝ)-(m-1:ℕ)
def height (m : ℕ) : ℝ := 10*(m:ℝ)^2
def bottom (i : Fin m) : P2 := (xc i,(xc i)^2-height m)
def vertex (j : Cap (Fin m)) : P2 := sign j.2 • bottom j.1
lemma vertex_opp (j : Cap (Fin m)) : vertex (opp j) = -vertex j := by
  rcases j with ⟨i,s⟩; cases s <;> ext <;> simp [vertex,opp,sign,smul_eq_mul]
lemma xc_bound (i : Fin m) : |xc i| ≤ (m:ℝ) := by
  have h : (i.val:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show i.val≤m-1 by omega)
  have he : ((m-1:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast Nat.sub_le m 1
  unfold xc; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

lemma xc_inj (i j : Fin m) (h : xc i=xc j) : i=j := by
  unfold xc at h
  apply Fin.ext; exact_mod_cast (show (i.val:ℝ)=(j.val:ℝ) by linarith)
/-- Unoriented base supporting form for the bottom/same-side edge, or right vertical wrap edge. -/
def baseLevel (i : Fin m) (p : P2) : ℝ :=
  if h : i.val+1<m then (2*xc i+2)*p.1-p.2-(height m+xc i*(xc i+2))
  else p.1-(m-1:ℕ)
def level (j : Cap (Fin m)) (p : P2) : ℝ := baseLevel j.1 (sign j.2 • p)
/-- Outward chart normal direction, L(n)=1. -/
def normal (j : Cap (Fin m)) : P2 := sign j.2 • (if j.1.val+1<m then (0,-1) else (1,0) : P2)
lemma normal_opp (j : Cap (Fin m)) : normal (opp j) = -normal j := by
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;> simp [normal,opp,sign,h,Prod.neg_mk]
lemma level_neg (j : Cap (Fin m)) (p : P2) : level (opp j) (-p)=level j p := by
  rcases j with ⟨i,s⟩
  cases s <;> simp only [level,opp,sign,Bool.not_false,Bool.not_true] <;> congr 1 <;> ext <;> simp [smul_eq_mul]
lemma level_shift (j : Cap (Fin m)) (p : P2) (t : ℝ) : level j (p+t • normal j)=level j p+t := by
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;>
    simp [level,baseLevel,normal,sign,h,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add] <;> ring
lemma level_affine (j : Cap (Fin m)) (p q : P2) (a b : ℝ) (hab : a+b=1) :
    level j (a • p+b • q)=a*level j p+b*level j q := by
  have hb : b=1-a := by linarith
  subst b
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;>
    simp [level,baseLevel,sign,h,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add] <;> ring
/-- Along a non-wrap bottom edge x_i+1 gives the origin, and the chart is just x−(x_i+1).
Along a wrap edge all points have x=m−1. Use signed scaled y for the chart. -/
def along (j : Cap (Fin m)) (p : P2) : ℝ :=
  if j.1.val+1<m then (sign j.2 • p).1-(xc j.1+1)
  else (sign j.2 • p).2 / (height m-((m-1:ℕ):ℝ)^2)
lemma along_shift (j : Cap (Fin m)) (p : P2) (t : ℝ) : along j (p+t • normal j)=along j p := by
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;>
    simp [along,normal,sign,h,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add]
end BL
