module

public import Pairing.TripCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The microscopic clock weights obey the same volume-independent bridge ceiling -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral Function Stopping

namespace Passage
variable {I B C X J J' : Type} [Fintype I] [Fintype B] [Fintype C]
  [Fintype X] [AddCommGroup X] {δ : I → X}
  {x y e f : X} {p : Bool → X} {s : Option Bool}
  {d : B → ℕ} {d' : C → ℕ} {u : B → ℝ} {u' : C → ℝ}
  {P Q : X → X → Word B I → Prop} {P' Q' : X → X → Word C I → Prop}
  {m L k N : ℕ} {σ H D Z η ε c : ℝ}

variable {Γ : Trip X B C I → Type} [∀ t, Fintype (Γ t)]
    {W : (Σ t, Γ t) → ℝ} {t : Trip X B C I}

variable [NeZero L] (g : Spectral.Grid δ L) [Nonempty I]
    (h : Fits I m N k σ D H ε η)
    (s₁ : IntervalCheck L d u σ H η)
    (s₂ : IntervalCheck L d' u' σ H η)
local notation "b₈" => (8:ℝ)^Fintype.card I
local notation "σ₀" => σ^Fintype.card I
include g h s₁ s₂

omit [Nonempty I] in
theorem ceiling_closed
    (hu : ∀ t, subtotal W t ≤ pay δ u u' P P' x y p none t) :
    (∑ a, W a) ≤ b₈/σ₀ := by
  refine (upper hu).trans ?_
  rw [← div_pow]
  exact joined_cap (Timetable.kernel g (h.schedule s₁) P)
    (Timetable.kernel g (h.schedule s₂) P').toSmooth

omit [Nonempty I] in
theorem ceiling_open {z : Bool}
    (hu : ∀ t, subtotal W t ≤ pay δ u u' P P' x y p (some z) t) :
    (∑ a, W a) ≤ (b₈)^2/(σ₀)^2 := by
  refine (upper hu).trans ?_
  rw [← div_pow,← div_pow]
  exact broken_cap (Timetable.kernel g (h.schedule s₁) P).toSmooth
    (Timetable.kernel g (h.schedule s₂) P').toSmooth

end Passage
end AH.Census.Group.Heat.Motion
