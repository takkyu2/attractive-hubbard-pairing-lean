module

public import Pairing.FarCases
public import Pairing.FarSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost summed over both endpoints and both times of an escape -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Records Wick.Clock Wick.Clock.Bundle Beacon Census Census.Group

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {n m w : ℕ} {δ : I → X} {i : I} {G : Spectral.Grid δ (side w)}
  {K M L a k D h₀ : ℕ} {ν H b' t U μ β : ℝ} {R : Finset (Coord n)}
  {T : Record X (side n)}


open AH.Census.Group.Heat AH.Census.Group.Heat.Motion

variable {B : Type} [Fintype B] {v : B → ℝ} {P : Finset (B × B)}
  {p : ℝ} {V : Finset X}

abbrev Route (P : Finset (B × B)) (V : Finset X) := ↥P × ↥V × ↥V

def fare (v : B → ℝ) (p : ℝ) (j : Route P V) := p * (v j.1.val.1 * v j.1.val.2)

omit [Fintype X] [AddCommGroup X] [Fintype B] in
theorem fare_nn (hv : ∀ b, 0 ≤ v b) (hp : 0 ≤ p) (j : Route P V) : 0 ≤ fare v p j :=
  mul_nonneg hp (mul_nonneg (hv _) (hv _))

omit [Fintype X] [AddCommGroup X] in
theorem fare_sum (hv : ∀ b, 0 ≤ v b) (hp : 0 ≤ p) (hu : ∑ b, v b ≤ H) :
    ∑ j : Route P V, fare v p j ≤ (V.card:ℝ)^2 * p * H^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (pairs_budget P hv hu) (by positivity))
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  simp only [fare,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  exact le_of_eq (by ring)

end AH.Sweep.Panel.Collection
