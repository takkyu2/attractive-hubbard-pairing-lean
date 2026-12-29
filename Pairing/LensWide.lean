module

public import Pairing.LensSize
public import Pairing.VeilGrants
public import Pairing.BeaconCost
public import Pairing.Packing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Large marked pairs pay for their own radius in coarse cells -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Lens
variable {Y₀ : Type} [Fintype C] [Fintype Y₀]
    {g : Y₀ → Y₀ → ℕ} {loc : Y₀ → C} {Z : Finset Y₀}
    {b N M K : ℕ} {r : Y₀ × Y₀} {u : Y₀}

open Sweep.Beacon Cubic
variable {v : ℝ} {L : Ω → Finset (Y₀ × Y₀)}

def wide (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (M : ℕ) (s : Spot C) :=
  (scan d g loc Z s).filter fun r => rad s ≤ M * (span g r + 1)

def edge (d : C → C → ℕ) (g : Y₀ → Y₀ → ℕ) (loc : Y₀ → C)
    (Z : Finset Y₀) (M : ℕ) (L : Ω → Finset (Y₀ × Y₀)) :=
  marked (wide d g loc Z M) (fun o _ r => r ∈ L o)

omit [Fintype C] [Fintype Y₀] in
theorem wide_price (hv : 1 ≤ v) (hq : 0 ≤ q) (hq' : q ≤ 1) (h : 8/v ≤ q^M)
    (hr : rad s ≤ M * (l+1)) : 8 * toll v l ≤ 3*q^rad s := by
  have hh : l+1 ≤ 7+14*l := by omega
  have hy : 0 < v := by linarith
  calc
    _ ≤ 8 * (1/v)^(l+1) := by
      rw [div_pow,one_pow]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hv hh)) (by norm_num)
    _ ≤ (8/v)^(l+1) := by
      rw [div_pow,one_pow,div_pow,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ (q^M)^(l+1) := pow_le_pow_left₀ (by positivity) h _
    _ ≤ q^rad s := by rw [← pow_mul]; exact pow_le_pow_of_le_one hq hq' hr
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Lens
end AH.Veil
