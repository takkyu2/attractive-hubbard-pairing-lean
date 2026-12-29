module

public import Pairing.ExamFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The witness of a key fixes all its reads, including every failed mass test -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Frame
variable (L : Frame C) (T : L.Lock) {i : L.I} {y : Pick L.Y} {x : L.X}

namespace Tests
variable {L} (P : L.Tests)
local notation "E₁" => P.exam b c

abbrev Key (b c : ℝ) := (P.exam b c).Key L.shutState

def pin (b c : ℝ) (z : L.State) : L.Lock where
  fixed := univ.filter ((P.exam b c).reads z)
  name := line z.1 z.2.1
  path := z.2.2

def keep (k : P.Key b c) : L.Lock := P.pin b c ((E₁).witness L.shutState k)

omit [Fintype C]

theorem efforts (k : P.Key b c) (i : L.I) (hi : i ∉ (P.keep k).fixed) : L.good b c i :=
  Classical.byContradiction fun h => hi (mem_filter.mpr ⟨mem_univ _,.inl h⟩)

theorem same (z w : L.State) :
    (P.pin b c z).agrees (line w.1 w.2.1) w.2.2 ↔ (E₁).follows z w := by
  constructor
  · intro h i hi
    have he := h i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact Prod.ext he.1 he.2
  intro h i hi
  exact Prod.mk.inj (h i (mem_filter.mp hi).2)

theorem replay (k : P.Key b c) (z : L.State) (hz : L.possibleState z)
    (ha : (P.keep k).agrees (line z.1 z.2.1) z.2.2) :
    (E₁).success z ∧ (P.keep k).fixed = (P.pin b c z).fixed := by
  let w := (E₁).witness L.shutState k
  have hw : (E₁).success w := ((E₁).spec L.shutState k).2.2.1
  have hf : (E₁).follows w z := (P.same w z).mp ha
  refine ⟨Exam.still hf hw hz,filter_congr fun i _ => ?_⟩
  exact or_congr_right (exists_congr fun r => Exam.repeat_test hf hw r i)

end Tests
end Frame
end AH.Fibre.Lane
