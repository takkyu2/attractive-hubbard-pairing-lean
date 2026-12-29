module

public import Pairing.EditionCurrent
public import Pairing.SpinResponse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing the discretized lower bound to the physical stiffness -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}

namespace Edition
open Filter Spectral

def current_bound (δ : I → X) (t U μ β : ℝ) (i₀ : I) (n : ℕ) (a₀ : ℝ) :=
  a₀ * (Sweep.partition δ t U μ β i₀ (side n) * Fintype.card X) ≤
    β * ∑ T : Record X (side n), Records.mass U β T *
      ((spacetime δ t U μ β i₀ T).det^2 * Sweep.score δ t U μ β i₀ T ^ 2)

theorem current_lower {L : ℕ} (hL : 0 < L) (hβ : 0 < β) (hU : 0 ≤ U)
    (h : ∃ᶠ n in atTop, current_bound δ t U μ β i₀ n c) :
    c ≤ stiffness δ t U μ β i₀ L - response δ t U μ β i₀ true L := by
  apply Sweep.response_from_score _ _ _ _ _ _ hL hβ hU
  intro hh
  apply h
  filter_upwards [mesh_limit.eventually hh] with n he
  intro hn
  apply he
  simp only [Sweep.grid_value]
  simpa only [current_bound,Sweep.partition,Sweep.grid_value] using hn

variable {ν : ℝ}
theorem stiffness_lower (g : Grid δ (side m)) (hδ : Simple δ)
    (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (w : Window t U ν β)
    (hμ : μ = chem (Fintype.card I) t U ν)
    (h : ∃ᶠ n in atTop, current_bound δ t U μ β i₀ n c) :
    c - 65536 * AH.scale t U * (side m:ℝ)^(Fintype.card I) * (1/2:ℝ)^(side m) ≤
      stiffness δ t U μ β i₀ (side m) := by
  subst μ
  have hr := (abs_le.mp (spin_and_pair g hδ hd w i₀).1).1
  have hp := current_lower (L := side m) (NeZero.pos _) (w.cold hd).hβ w.hU.le h
  linarith only [hr,hp]

end Edition

end AH.Fibre.Lane
