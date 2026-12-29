module

public import Pairing.SocketBill
public import Pairing.SocketStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Converting squared determinant comparisons to differences of the log correction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock

variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {R : Type} [Fintype R]
  (W : I → Pick Y → X → ℝ) (G : Graph I (Pick Y) X R)
  (M : (I → Pick Y) → (I → X) → Finset I → SqR σ)
  {f f' : I → X}

variable [Fintype I] [Fintype σ] [DecidableEq σ]
local notation "L₀" => (line r w)
local notation "V₀" => (correction A W G M)

variable {A W G M}
  (ha : A.Distinct) (hw : singly w)
local notation "V₁" => V₀ L₀ f
local notation "P₀" => (price W G L₀ f)
local notation "Φ" => (fun U => Real.log (Ends.value (links A L₀ U) (M L₀ f U)))

include ha hw

theorem first :
    Roll.change V₁ i S = Roll.change Φ i S -
      Roll.change P₀ i S := by
  simp only [Roll.change,correction,ha.mass hw]
  ring

theorem second (hi : i ∉ S) (hne : i ≠ j) (hd : separate G i j) :
    Roll.change (Roll.change V₁ i) j S =
      Φ (insert i (insert j S)) - Φ (insert i S) - Φ (insert j S) + Φ S := by
  rw [Roll.change,first ha hw,first ha hw]
  have he := price_far W G (l := L₀) (f := f) hi hne hd
  rw [Roll.change,sub_eq_zero] at he
  rw [he]
  simp only [Roll.change]
  ring

theorem first_le {x y e t : ℝ} (h : |Roll.change Φ i S - 2*(x-y)| ≤ e)
    (hp : |Roll.change P₀ i S - 2*(x-y)| ≤ t) :
    |Roll.change V₁ i S| ≤ e+t := by
  rw [first ha hw]
  exact (abs_sub_le _ (2*(x-y)) _).trans
    (add_le_add h ((abs_sub_comm _ _).le.trans hp))

end Socket
end AH.Fibre.Lane
