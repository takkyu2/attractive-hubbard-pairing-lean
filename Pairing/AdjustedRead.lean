module

public import Pairing.RowTransition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A vanishing error away from repeated stage labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep
open Wick.Clock GibbsTrace Records
variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β : ℝ} {i : I} {N : ℕ} {R : Record X N}
  {v w : Fin N} {s : Stamp N (width X I)}

local notation "m" => width X I
local notation "τ" => tick m

local notation "B" => runBand X I
local notation "J" => unionBand (X := X) (I := I)
local notation "M" => spacetime δ t U μ β i R
local notation "Λ" => lines δ t U μ β R
local notation "ℛ" => finePins I R
local notation "d" => (m+1 : ℕ)
local notation "b" => (dt N * (β*t))

variable {q : ℝ}
local notation "D" => (envelope X I β t / q)

def readingDrift (X I : Type) [Fintype X] [Fintype I] (β t q : ℝ) :=
  let r := ((width X I+1 : ℕ):ℝ)
  let a := envelope X I β t/q
  2*r*(β*t*(2*a))

def coincide (X I : Type) [Fintype X] [Fintype I] (β t q : ℝ) :=
  let r := ((width X I+1 : ℕ):ℝ)
  let a := envelope X I β t/q
  2*(a+2*r)

theorem adjusted (ht : 0 < t) (hβ : 0 < β) (hμ : |μ+U/2| ≤ t)
    (hq : 0 < q) (hr : q ≤ |(M).det|) (hb : 4*(d:ℝ)*b ≤ 1)
    (hv : R v = none) (hw : R w = none) (h₀ : 0 < v.val) (j k : Index X I) (x y : X) :
    |M⁻¹ (gateSlot v j,x) (gateSlot w k,y)| ≤
      |distinctRead δ t U μ β i R v w x y| + dt N * readingDrift X I β t q +
        if v = w then coincide X I β t q else 0 := by
  by_cases he : v = w
  · subst w
    rw [ite_eq_left rfl]
    apply le_add_of_nonneg_of_le
    · unfold readingDrift envelope dt; positivity
    refine (gate_equal ht hβ hμ hq hr hb hv h₀ j k x y).trans ?_
    have hD : 0 ≤ D + 2*(d:ℝ) := by unfold envelope; positivity
    change _ ≤ 2*(D+2*(d:ℝ))
    linarith only [mul_le_mul_of_nonneg_right hb hD]
  rw [ite_eq_right he,add_zero]
  refine (gate_different ht hβ hμ hq hr hb hv hw he j k x y).trans_eq ?_
  unfold readingDrift; dsimp only; ring

end AH.Sweep
