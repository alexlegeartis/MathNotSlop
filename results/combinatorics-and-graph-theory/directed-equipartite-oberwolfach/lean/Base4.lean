import Cert
import Mathlib.Tactic.FinCases
open Function
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Oberwolfach.Base4
abbrev V:=Fin 12
abbrev I:=Fin 12
def S (i:I) (x:V):Prop := x.val/3≠i.val/3
def E (x y:V):Prop := x.val/3≠y.val/3
instance (i:I) (x:V) : Decidable (S i x) := inferInstanceAs (Decidable (x.val/3≠i.val/3))
instance (x y:V) : Decidable (E x y) := inferInstanceAs (Decidable (x.val/3≠y.val/3))
def Nxt : Array ℕ := #[1217245663745216985727104,916203880286405433262208,1064967718804962114830464,303412844827163953857414,2371061368420850304007,151134899886943706923784,760329254285982688265481,459287614375011211691402,608051381957475715679371,1674162073204035720135171,1674161929656127195234948,1674162000592253197812101]
def Lkp : Array ℕ := #[1217245663745216985694208,1064967718804962114797568,916203880286405433229312,303412844826991075132294,151134899886770828198664,2371061368247971578887,760328673858192431826185,608050801529685459240075,459287033947220955252106,144678414798897667,72066632276574597,1130506273997444]
def packedGet (r k:ℕ) : ℕ := (r >>> (7*k)) % 128
def next (i:I) (x:V) : V := Fin.ofNat 12 (packedGet (Nxt[i.val]?.getD 0) x.val)
def lookup (x y:V) : I := Fin.ofNat 12 (packedGet (Lkp[x.val]?.getD 0) y.val)
theorem hclosed : ∀ i:I, ∀ x:V, S i x → S i (next i x) := by intro i; fin_cases i <;> decide +kernel
theorem hvalid : ∀ i:I, ∀ x:V, S i x → E x (next i x) := by intro i; fin_cases i <;> decide +kernel
theorem hperiod : ∀ i:I, ∀ x:V, S i x → (next i)^[3] x=x := by intro i; fin_cases i <;> decide +kernel
theorem hleast : ∀ i:I, ∀ x:V, S i x → ∀ k:Fin 3, 0<k.val → (next i)^[k.val] x≠x := by intro i; fin_cases i <;> decide +kernel
theorem hinv : ∀ i:I, ∀ x:V, S i x → lookup x (next i x)=i := by intro i; fin_cases i <;> decide +kernel
theorem hhit : ∀ x y:V, E x y → S (lookup x y) x ∧ next (lookup x y) x=y := by intro i; fin_cases i <;> decide +kernel
def design : Design V I 3 E S := certDesign next lookup hclosed hvalid hperiod
  (fun i x hx=>leastFin (hleast i x hx)) hinv hhit
end Oberwolfach.Base4
