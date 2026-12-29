module

public import Pairing.FixedChoices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing any joint spatial test to a smaller comparison distance -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

variable {d' : C → C → ℕ} {X : Ω → Finset C}

theorem pack.increase {S : Finset (Spot C)} (hs : pack d' S) (hi : ∀ a b, d' a b ≤ d a b) : pack d S :=
  fun s h t h' ht => lt_of_lt_of_le (hs s h t h' ht) (hi ..)

theorem Rare.reduce (h : Rare μ d X p) (hi : ∀ a b, d' a b ≤ d a b) : Rare μ d' X p := by
  obtain ⟨E,l,hc,hj⟩ := h
  exact ⟨E,l,hc,fun U hu => hj U (hu.increase hi)⟩

end AH.Veil
