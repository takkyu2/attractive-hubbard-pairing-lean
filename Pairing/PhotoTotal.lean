module

public import Pairing.PhotoMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Resolving the entire static exponent into space-time sums -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Photo

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "Δ" => dt (side n)
local notation "𝓥" => Fin (side n)

variable [Fintype σ] [Fintype τ]

def bond (δ : I → X) (T : Record X (side n)) (A : σ → Block X I n) (r : X × X) (u : 𝓥) :=
  if nextTo δ r.1 r.2 then shared T A r.1 r.2 u else 0

theorem bond_eq (δ : I → X) (T : Record X (side n)) (A : σ → Block X I n)
    (r : X × X) (u : 𝓥) : bond δ T A r u = ∑ i, ∑ j, ray δ T (A i) (A j) r u := by
  simp only [bond,shared,observe,ray,ite_sum_zero,← ite_and,and_comm,and_left_comm]

omit [AddCommGroup X] in
theorem days (T : Record X (side n)) (A : σ → Block X I n) :
    ∑ x, ∑ u, day T A x u = ∑ i, diagonalTime I T (A i) := by
  change ∑ x, ∑ u, ∑ i, beam T (A i) x u = _
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  simp only [beam_total]

theorem bonds (δ : I → X) (T : Record X (side n)) (A : σ → Block X I n) :
    ∑ r, ∑ u, bond δ T A r u = ∑ i, ∑ j, contact δ T (A i) (A j) := by
  simp_rw [bond_eq]
  conv_lhs =>
    arg 2
    ext r
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [ray_total]

theorem total (δ : I → X) (t U μ β : ℝ) (T : Record X (side n)) (A : σ → Block X I n) :
    2 * mainCost δ t U μ β T A =
      (2 * Δ * β * (μ+U/2)) * (∑ x, ∑ u, day T A x u) +
      (Δ * β * t)^2 * (∑ r, ∑ u, bond δ T A r u) := by
  rw [mainCost,days,bonds]
  ring

end Photo
end AH.Census.Group
