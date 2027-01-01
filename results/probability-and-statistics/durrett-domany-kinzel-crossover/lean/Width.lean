import Count
import BackCore
import Marginal
namespace DK
open Set MeasureTheory
open scoped Classical
def hitE (t : ℕ) (y a b : ℤ) : Set Omega :=
 {ω | y ∈ MR false ω 0 t (Icc a b)}
lemma hdiff (p : Params) (t : ℕ) (y a b : ℤ) :
 P p (hitE t y a b) - P p (hitE t y a (b-1)) =
 P p (hitE t y a b \ hitE t y a (b-1)) := by
 have sub : hitE t y a (b-1) ⊆ hitE t y a b := fun ω h =>
    run_mono (env ω) alive alive 0 (Icc_subset_Icc le_rfl (by omega : b-1≤b))
      (fun _ _ h => h) t h
 exact (measureReal_sdiff sub (MR_mem_meas false 0 t (Icc a (b-1)) y) (μ:=law p)).symm
lemma hit_translate (p : Params) (t : ℕ) (y a b : ℤ) :
 P p (hitE t y a b) = P p (hitE t 0 (a-y) (b-y)) := by
 have e : (fun z : ℤ => y+z) '' Icc (a-y) (b-y) = Icc a b := by
   ext k; simp only [mem_image,mem_Icc]
   constructor
   · rintro ⟨z,hz,h⟩; omega
   · intro h; exact ⟨k-y,by omega,by omega⟩
 have h := member_shift p false 0 t y 0 (Icc (a-y) (b-y))
 rw [e,add_zero] at h
 exact h
noncomputable def W (p : Params) (t j : ℕ) :=
 count p false 0 t (Finset.Icc 0 ((j:ℤ)-1))
lemma W_on (p : Params) (t j N : ℕ) (h : j ≤ N+1) :
 W p t j = ∑ i ∈ Finset.range (N+t+1), P p (hitE t i 0 ((j:ℤ)-1)) := by
 let B := (Finset.range (N+t+1)).image (fun i : ℕ => (i:ℤ))
 have hs (ω : Omega) : MR false ω 0 t (↑(Finset.Icc 0 ((j:ℤ)-1)):Set ℤ) ⊆ (B:Set ℤ) := by
   intro y hy
   obtain ⟨x,hx,hl,hr⟩ := run_loc _ _ _ _ _ _ hy
   simp only [Finset.mem_coe,Finset.mem_Icc] at hx
   exact Finset.mem_image.mpr ⟨y.toNat,Finset.mem_range.mpr (by omega),by omega⟩
 unfold W
 rw [count_on p false 0 t _ B hs]
 unfold B
 rw [Finset.sum_image (by intro i _ k _ h; change (i:ℤ)=(k:ℤ) at h; exact_mod_cast h)]
 simp only [hitE,Finset.coe_Icc]
lemma W_inc (p : Params) (t j : ℕ) (hj : 0<j) :
    W p t (j+1) - W p t j = D p t 1 := by
 let a : ℤ := -(t:ℤ)-1
 let F := fun i : ℕ => P p (hitE t 0 a ((j:ℤ)-i))
 have aux (i : ℕ) (hi : i ∈ Finset.range (j+t+1)) :
     P p (hitE t i 0 (j:ℤ)) - P p (hitE t i 0 ((j:ℤ)-1)) = F i - F (i+1) := by
   have h := Finset.mem_range.mp hi
   unfold F
   rw [hit_translate p t i 0 j,hit_translate p t i 0 ((j:ℤ)-1),
       show (j:ℤ)-1-i=(j:ℤ)-i-1 by omega,
       show (j:ℤ)-↑(i+1)=(j:ℤ)-i-1 by omega,hdiff,hdiff]
   congr 1
   ext ω
   exact (marginal (env ω) 0 t (y:=0) (by omega : 0-(i:ℤ)<(j:ℤ)-i)).trans
     (marginal (env ω) 0 t (y:=0) (by unfold a; omega : a<(j:ℤ)-i)).symm
 have h0 : F 0 = D p t 1 := by
   rw [← full_layer p t 0]
   unfold F
   congr 1
   ext ω
   constructor
   · exact fun h => run_mono (env ω) alive alive 0 (subset_univ _) (fun _ _ h=>h) t h
   intro h
   have q := (dual (env ω) alive 0 t univ {0}).mp ⟨0,h,rfl⟩
   rw [reverse_anc,univ_inter] at q
   change (back (revA (env ω) 0 t) alive 0 {0} t).Nonempty at q
   obtain ⟨x,hx⟩ := q
   have bounds : x∈Icc a ((j:ℤ)-↑(0:ℕ)) := by
     rcases back_interval (revA (env ω) 0 t) 0 t 0 with e|⟨l,r,_,hl,hr,e⟩
     · rw [e] at hx; exact False.elim hx
     rw [e] at hx
     simp only [mem_Icc] at hx ⊢
     unfold a; omega
   have u := dual (env ω) alive 0 t (Icc a ((j:ℤ)-↑(0:ℕ))) {0}
   rw [reverse_anc] at u
   obtain ⟨y,hy,he⟩ := u.mpr ⟨x,bounds,hx⟩
   have : y=0 := he
   subst y; exact hy
 have hend : F (j+t+1) = 0 := by
   unfold F
   rw [show (j:ℤ)-↑(j+t+1)=a by unfold a; omega]
   have emp : hitE t 0 a a = ∅ := by
     apply eq_empty_of_forall_notMem
     intro ω h
     obtain ⟨x,hx,_,hr⟩ := run_loc (env ω) alive 0 t (Icc a a) 0 h
     simp only [mem_Icc] at hx
     unfold a at hx; omega
   rw [emp,P_empty]
 rw [W_on p t (j+1) j le_rfl,W_on p t j j (by omega),
     show (↑(j+1):ℤ)-1=j by omega, ← Finset.sum_sub_distrib,
     Finset.sum_congr rfl aux,Finset.sum_range_sub',h0,hend,sub_zero]
end DK
