module

public import Pairing.RayBlock
public import Pairing.RayFair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two independent digits at each block and scale -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

abbrev Slot (w : ℕ) := Fin (w+1) × Fin (w+1)
abbrev Color (i : ℕ) := Bool → Fin (8^i)
abbrev Alphabet (p : Slot w) := Color p.1.val
abbrev Sample (w : ℕ) := Draw (Alphabet (w := w))

theorem colors (i : ℕ) : Fintype.card (Color i) = 64^i := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul,mul_comm,pow_mul]
  rfl

abbrev slot (hi : i ≤ w) (hb : b ≤ w) : Slot w :=
  (⟨i,Nat.lt_succ_of_le hi⟩,⟨b,Nat.lt_succ_of_le hb⟩)

def digit (o : Sample w) (i b : ℕ) (d : Bool) : ℕ :=
  if h : i ≤ w ∧ b ≤ w then (o (slot h.1 h.2) d).val else 0

theorem digit_lt (o : Sample w) (i b : ℕ) (d : Bool) : digit o i b d < 8^i := by
  unfold digit
  split
  · exact Fin.isLt _
  positivity

namespace Block

variable (h : Block w i b s t) (o : Sample w) (x : Color i) (d : Bool)

def write := update o (slot h.scale h.place) x

theorem same : digit (h.write o x) i b d = (x d).val := by
  unfold digit write
  rw [dite_eq_left (And.intro h.scale h.place),update_self]

theorem other {j r : ℕ} (hne : j ≠ i ∨ r ≠ b) :
    digit (h.write o x) j r d = digit o j r d := by
  unfold digit write
  split
  next ha =>
    have hn : slot ha.1 ha.2 ≠ slot h.scale h.place := by
      intro he
      have hj : j = i := congrArg (fun p => p.1.val) he
      have hr : r = b := congrArg (fun p => p.2.val) he
      tauto
    rw [update_of_ne hn]
  rfl

theorem expectation {F V : Sample w → ℝ} (hp : ∀ o, 0 ≤ V o)
    (hu : ∀ o x, V (h.write o x) = V o)
    (hb : ∀ o, ∑ x : Color i, F (h.write o x) ≤ c) :
    fair (Sample w) (fun o => V o * F o) ≤ (1/(64:ℝ)^i) * (c * fair (Sample w) V) := by
  have he := slot_bound (Y := Alphabet) (slot h.scale h.place) (F := F) hp hu hb
  change _ ≤ (1/(Fintype.card (Color i):ℝ)) * _ at he
  rwa [colors,Nat.cast_pow,Nat.cast_ofNat] at he

end Block
end AH.Cubic.RayPath
