import FibreChord
import Connect
open Finset
namespace Trace
variable {n d s a b : ℕ}
def inStar (i : Fin n) : Family n d s a b :=
  (fun U => if i∈U.val then ∅ else univ, fun U => if i∈U.val then univ else ∅)
def outStar (i : Fin s) : Family n d s a b :=
  (fun _=>star i,fun _=>star i)
lemma inStar_valid (i : Fin n) : Valid (inStar i : Family n d s a b) := by
  constructor
  · intro U; unfold inStar; by_cases h : i∈U.val <;> simp [h,Cross]
  · intro U V h; unfold inStar
    by_cases hU : i∈U.val <;> by_cases hV : i∈V.val
    · exact (Finset.disjoint_left.mp h hU hV).elim
    all_goals simp [hU,hV,Cross]
lemma outStar_valid (i : Fin s) : Valid (outStar i : Family n d s a b) := by
  have H {v w : ℕ} : Cross (star (k:=v) i) (star (k:=w) i) :=
    fun u hu v hv hd => Finset.disjoint_left.mp hd (mem_star _ _ |>.mp hu) (mem_star _ _ |>.mp hv)
  exact ⟨fun _ => H,fun _ _ _ => H⟩
lemma inStar_complete (hab : a+b≤s) (i : Fin n) :
    (inStar i : Family n d s a b) = complete (inStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2 := by
  apply Prod.ext
  · funext U
    unfold inStar complete
    by_cases h : i∈U.val
    · simp [h,full_bad hab]
    · simp [h,empty_bad]
  · rfl
lemma bad_star (hb : 0<b) (hab : a+b≤s) (i : Fin s) :
    bad a (star (k:=b) i) = (star (k:=a) i)ᶜ := by
  ext u
  rw [mem_bad,mem_compl,mem_star]
  constructor
  · rintro ⟨v,hv,hd⟩ hu
    exact Finset.disjoint_left.mp hd hu (mem_star _ _ |>.mp hv)
  · intro hi
    have H : ({i}:Finset (Fin s)) ⊆ u.valᶜ := by simpa
    obtain ⟨v,hvi,hvu,hcard⟩ := exists_subsuperset_card_eq H (by simpa) (by rw [compl_card u]; omega)
    exact ⟨⟨v,hcard⟩,mem_star _ _ |>.mpr (hvi (mem_singleton_self _)),(disjoint_iff_compl.mpr hvu).symm⟩
lemma outStar_complete (hb : 0<b) (hab : a+b≤s) (i : Fin s) :
    (outStar i : Family n d s a b) = complete (outStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2 := by
  apply Prod.ext
  · funext U; simp [complete,outStar,bad_star hb hab]
  · rfl
noncomputable def G (s a b : ℕ) := B0 s b-A0 s a
noncomputable def H (s a b : ℕ) := D s b-J s a
noncomputable def MX (n d s a b : ℕ) := N n d*A0 s a+alpha n d*G s a b
noncomputable def MY (n d s a b : ℕ) := N n d*A0 s a+N n d*H s a b
lemma inStar_size (hd : 0<d) (hdc : 2*d<n) (hab : a+b≤s) (i : Fin n) :
    (size (inStar i : Family n d s a b):ℝ)=MX n d s a b := by
  have E := size_complete (a:=a) (inStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2
  rw [← inStar_complete hab i] at E
  have E' (U : Layer n d) : (((inStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2 U).card:ℝ) -
        ((bad a ((inStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2 U)).card:ℝ) =
      if i ∈ U.val then G s a b else 0 := by
    by_cases hi : i∈U.val <;> simp [inStar,hi,full_bad hab,empty_bad,G,A0,B0]
  simp_rw [E'] at E
  rw [← sum_filter] at E
  change _ = _ + ∑ U ∈ star i, G s a b at E
  rw [sum_const,nsmul_eq_mul,star_count i hd] at E
  simpa [MX,N,alpha,A0] using E
lemma outStar_size (ha : 0<a) (hb : 0<b) (hs : 2*b≤s) (hab : a<b) (i : Fin s) :
    (size (outStar i : Family n d s a b):ℝ)=MY n d s a b := by
  have E := size_complete (a:=a) (outStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2
  rw [← outStar_complete hb (by omega) i] at E
  have E' (U : Layer n d) : (((outStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2 U).card:ℝ) -
        ((bad a ((outStar (n:=n) (d:=d) (s:=s) (a:=a) (b:=b) i).2 U)).card:ℝ) = H s a b := by
    simp only [outStar,bad_star hb (show a+b≤s by omega),card_compl,star_count i hb,star_count i ha]
    have Hc := card_le_univ (star (k:=a) i)
    rw [star_count i ha] at Hc
    rw [Nat.cast_sub Hc,layer_card]
    unfold H D J
    have P := Nat.choose_succ_succ' (s-1) (a-1)
    rw [Nat.sub_add_cancel (show 1≤s by omega),Nat.sub_add_cancel ha] at P
    have P' : (s.choose a:ℝ)=((s-1).choose (a-1):ℝ)+(s-1).choose a := by exact_mod_cast P
    linarith
  simp_rw [E'] at E
  simp only [sum_const,card_univ,nsmul_eq_mul] at E
  simpa [MY,N,A0] using E
lemma outside_nbr (hd : 0<d) (hn : 2*d<n) (V : Layer n d) (i : Fin n) (hi : i∉V.val) :
    ∃ U ∈ star (k:=d) i, Disjoint U.val V.val := by
  have S : ({i}:Finset (Fin n))⊆V.valᶜ := by simpa
  obtain ⟨u,hI,hV,hu⟩ := exists_subsuperset_card_eq S (by simpa) (by rw [compl_card V]; omega)
  exact ⟨⟨u,hu⟩,mem_star _ _ |>.mpr (hI (mem_singleton_self _)),disjoint_iff_compl.mpr hV⟩
end Trace
