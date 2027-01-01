import Models
import Frames
import PentDecode
import Table32
import Table62
import Table64
import Kirkman
import OneHole
import FillHole
import Assemble
import Reduction
namespace Oberwolfach

abbrev Known := ∀ n t : ℕ, 3 ≤ n → t.Prime → 5 ≤ t →
      (n%2=1 ∨ n%4=0 ∨ n%6=0) → Complete n t t
abbrev KirkmanPrior := ∀ u : ℕ, 4 ≤ u → Nonempty (KirkmanData u)

lemma oddPrime {t:ℕ} (ht:t.Prime) (h:5≤t) : t%2=1 := ht.eq_two_or_odd.resolve_left (by omega)
lemma primeCase {t:ℕ} (ht:t.Prime) (h:5≤t) : t=5 ∨ 7≤t := by
  have := oddPrime ht h
  omega

theorem inc32 (t:ℕ) (ht:t.Prime) (h:7≤t) : Incomplete 3 2 t := by
  letI : Fact t.Prime := ⟨ht⟩
  exact ⟨localLift T32.word (by decide) (by omega) (by have := oddPrime ht (by omega); omega) (by omega)⟩

theorem inc62 (t:ℕ) (ht:t.Prime) (h:5≤t) : Incomplete 6 2 t := by
  rcases primeCase ht h with rfl|h7
  · exact pent62
  letI : Fact t.Prime := ⟨ht⟩
  exact ⟨localLift T62.word (by decide) (by omega) (by have := oddPrime ht h; omega) (by omega)⟩

theorem inc64 (t:ℕ) (ht:t.Prime) (h:5≤t) : Incomplete 6 4 t := by
  rcases primeCase ht h with rfl|h7
  · exact pent64
  letI : Fact t.Prime := ⟨ht⟩
  exact ⟨localLift T64.word (by decide) (by omega) (by have := oddPrime ht h; omega) (by omega)⟩

theorem complete10 (known:Known) (t:ℕ) (ht:t.Prime) (h:5≤t) : Complete 10 t t := by
  letI : Fact t.Prime := ⟨ht⟩
  exact fromLocal (a:=6) (h:=4) (by decide) (fillHole (Classical.choice (inc64 t ht h))
    (asZ (known 4 t (by decide) ht h (by decide))))

theorem complete14 (known:Known) (t:ℕ) (ht:t.Prime) (h:5≤t) : Complete 14 t t := by
  rcases primeCase ht h with rfl|h7
  · exact pent14
  letI : Fact t.Prime := ⟨ht⟩
  have fr := frameLift base4 (t:=t) (by omega) (oddPrime ht h) (by omega)
  have D := Classical.choice (inc32 t ht h7)
  have H := asSum (a:=3) (h:=2) (by decide) (known 5 t (by decide) ht h (by decide))
  exact fromAssembled (by decide) (assemble (0:Fin 4) fr D H)

theorem frame22 (t:ℕ) (ht:t.Prime) (h:5≤t) : Frame 7 3 t := by
  rcases primeCase ht h with rfl|h7
  · exact pentFrame
  letI : Fact t.Prime := ⟨ht⟩
  exact ⟨frameLift base7 (by omega) (oddPrime ht h) h7⟩

theorem complete22 (known:Known) (t:ℕ) (ht:t.Prime) (h:5≤t) : Complete 22 t t := by
  letI : Fact t.Prime := ⟨ht⟩
  have fr := Classical.choice (frame22 t ht h)
  have H := asSum (a:=3) (h:=1) (by decide) (known 4 t (by decide) ht h (by decide))
  haveI : IsEmpty (Fin ((1-1)*t)) := by simpa using (inferInstance : IsEmpty (Fin 0))
  exact fromAssembled (by decide) (assemble (0:Fin 7) fr (oneHole H) H)

theorem largeCases (known:Known) (stinson:KirkmanPrior)
    (u h t:ℕ) (hu:4≤u) (hh:h=2 ∨ h=4) (ht:t.Prime) (h5:5≤t) : Complete (6*u+h) t t := by
  letI : Fact t.Prime := ⟨ht⟩
  have fr := liftFrame (Classical.choice (stinson u hu)) (asZ (known 3 t (by decide) ht h5 (by decide)))
  let g : Fin u := ⟨0,by omega⟩
  rcases hh with rfl|rfl
  · have D := Classical.choice (inc62 t ht h5)
    have H := asSum (a:=6) (h:=2) (by decide) (known 8 t (by decide) ht h5 (by decide))
    have R := fromAssembled (by decide) (assemble g fr D H)
    simpa [Nat.mul_comm u 6] using R
  · have D := Classical.choice (inc64 t ht h5)
    have H := fillHole D (asZ (known 4 t (by decide) ht h5 (by decide)))
    have R := fromAssembled (by decide) (assemble g fr D H)
    simpa [Nat.mul_comm u 6] using R

end Oberwolfach
