module

public import Pairing.ExamLive
public import Pairing.ExamSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use lifts and score errors specified on the unrevealed closed paths -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Album
variable [Fintype J] (A : Album C J)

variable {L : ℕ} {v₀ : E → ℤ} {D₀ : ℝ}

structure Lifts (A : Album C J) (u v : E → C) (L : ℕ) (v₀ : E → ℤ) where
  start : ∀ j, (A.L j).I → ℤ
  finish : ∀ j, (A.L j).Y → ℤ
  base : C → ℤ
  chart : ∀ j, Assigned.Chart u v (A.L j).d L (finish j) base v₀
  rise : ∀ j, (A.L j).Perm → (A.L j).Paths → (A.L j).I → ℤ
  short : ∀ j r f, A.cost j r f ≠ 0 → ∀ i, Assigned.From L (start j i)
    (finish j (r i)) (rise j r f i)

namespace Lifts
variable {A} (S : A.Lifts u v L v₀)

def turns : A.Field := fun j r f => ((∑ i, S.rise j r f i : ℤ):ℝ)/L

def error (W : A.Field) (D₀ : ℝ) :=
  ∀ j r f r' f', A.cost j r f ≠ 0 → A.cost j r' f' ≠ 0 →
    |W j r f - W j r' f' - (S.turns j r f - S.turns j r' f')| ≤ D₀

variable (T : A.Fits u v p ρ B k N D b a c ξ)
def axis : T.sheet.Lifts L v₀ where
  start j := S.start j.1
  finish j := S.finish j.1
  base := S.base
  chart j := S.chart j.1
  rise j := S.rise j.1
  short j r f h := S.short _ r f (T.live j r f h).1

omit [Fintype J] in
theorem exact {W : A.Field} (he : S.error W D₀) :
    (S.axis T).error (T.lift W) D₀ :=
  fun j r f r' f' h h' => he _ r f r' f' (T.live j r f h).1 (T.live j r' f' h').1
end Lifts

end Album
end AH.Fibre.Lane
