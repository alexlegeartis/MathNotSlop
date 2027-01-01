import Sample
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem sample_net {f : U E→E} (hf : Selector f) (A : Arc E)
    {r s ε : ℝ} (hr : 0<r) (hs : 0<s) (t : ℕ→ℝ) (N : ℕ) (hN : 0<N)
    (h0 : t 0=0) (hend : A.L<t N+5*r/2) (hts : ∀ i, t i∈Icc 0 A.L)
    (hstep : ∀ i<N, t i≤t (i+1) ∧ t (i+1)≤t i+5*r/2)
    (hU : ∀ x∈Icc 0 A.L, ∀ y∈Icc 0 A.L, |x-y|≤5*r → ‖A.u x-A.u y‖≤ε/3)
    (hbound : ∀ x∈Icc 0 A.L, s*|gap A.u (signedBase f A true) x|≤ε/3)
    (net : ∀ v : U E, ∃ t∈Icc 0 A.L, ‖v.val-A.u t‖<ε/3 ∨ ‖v.val+A.u t‖<ε/3) :
    ∀ u : U E, ∃ i≤N, ‖signedTrack f A (parity i) s (t i)-f u‖≤ε := by
  let G := gap A.u (signedBase f A true)
  intro u
  obtain ⟨x,hx',hnet⟩ := net u
  obtain ⟨i,hi,Hi,Hj⟩ := meshPair hr hN (by rw [h0]; exact hx'.1)
    (hx'.2.trans hend.le) hstep
  have near (j : ℕ) (hj : |x-t j|≤5*r) : ‖A.u x-A.u (t j)‖≤ε/3 := by
    exact hU x hx' (t j) (hts j) hj
  have mk (b : Bool) (h : ‖u.val-(signedDir A b x).val‖<ε/3) :
      ∃ j≤N, ‖signedTrack f A (parity j) s (t j)-f u‖≤ε := by
    obtain ⟨j,hj,hpar,htj⟩ : ∃ j≤N, parity j=b ∧ |x-t j|≤5*r := by
      by_cases H : parity i=b
      · exact ⟨i,hi.le,H,Hi⟩
      · refine ⟨i+1,hi,?_,Hj⟩
        rw [parity_succ]
        exact (bool_other H).symm
    have Hdir : ‖(signedDir A b x).val-(signedDir A b (t j)).val‖≤ε/3 := by
      cases b
      · change ‖-A.u x- -A.u (t j)‖≤ε/3
        rw [show -A.u x- -A.u (t j) = -(A.u x-A.u (t j)) by abel,norm_neg]
        exact near j htj
      · exact near j htj
    have H1 : ‖f (signedDir A b (t j))-f (signedDir A b x)‖≤ε/3 :=
      (firm_lipschitz hf _ _).trans (by rwa [norm_sub_rev])
    have H2 : ‖f (signedDir A b x)-f u‖≤ε/3 :=
      (firm_lipschitz hf _ _).trans (by rw [norm_sub_rev]; exact h.le)
    have H3 : ‖(s*G (t j))•(signedDir A b (t j)).val‖≤ε/3 := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.le,(signedDir A b (t j)).property,mul_one]
      exact hbound (t j) (hts j)
    refine ⟨j,hj,?_⟩
    change ‖signedTrack f A (parity j) s (t j)-f u‖≤ε
    rw [hpar]
    change ‖f (signedDir A b (t j))+(s*G (t j))•(signedDir A b (t j)).val-f u‖≤ε
    have Ed : f (signedDir A b (t j))+(s*G (t j))•(signedDir A b (t j)).val-f u =
        ((f (signedDir A b (t j))-f (signedDir A b x))+(f (signedDir A b x)-f u))+
        (s*G (t j))•(signedDir A b (t j)).val := by abel
    rw [Ed]
    have K := norm_add_le ((f (signedDir A b (t j))-f (signedDir A b x))+(f (signedDir A b x)-f u))
      ((s*G (t j))•(signedDir A b (t j)).val)
    have J := norm_add_le (f (signedDir A b (t j))-f (signedDir A b x)) (f (signedDir A b x)-f u)
    linarith
  rcases hnet with H|H
  · exact mk true H
  · exact mk false (by change ‖u.val- -A.u x‖<ε/3; simpa using H)
end CW
