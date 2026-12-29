module

public import Pairing.LaneSheet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unnormalized probability test required only of the closed path measure -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

namespace Sheet
variable [Fintype J] (S : Sheet u v p b η J)

open Veil
variable {ρ : C → C → ℕ} {H : ℝ}

def short (H : ℝ) (j : J) (r : (S.L j).Perm) (x : C) :=
  supply (S.L j).G (S.L j).d (shut _) r x < H

def marks (H : ℝ) (d : C → C → ℕ) (a : ℝ) :=
  ∃ (P : ∀ j, (S.L j).Perm → (S.L j).Paths → Spot C → Prop) (k : ℕ),
    (∀ j r f s, P j r f s → s.1 < k) ∧
    (∀ j r f c, S.short H j r c → ∃ i, P j r f (i,c)) ∧
    (∀ U, pack d U →
      S.sum (fun j r f => bit (∀ s ∈ U, P j r f s)) ≤ S.closedMass * Veil.fee a U)

theorem initial (h : S.marks H ρ a) : S.mix.before H ρ a := by
  obtain ⟨P,k,h₁,h₂,h₃⟩ := h
  refine ⟨P,k,h₁,fun j r f x hx => h₂ j r f x (mem_filter.mp hx).2,?_⟩
  intro U hu
  rw [S.mass]
  exact (S.sums (fun j r f => bit (∀ s ∈ U, P j r f s))).le.trans (h₃ U hu)

end Sheet
end AH.Fibre.Lane
