module

public import Pairing.PulseSelect
public import Pairing.PulseFare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Existence and uniqueness of the physical record of one accepted route -/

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

open AH.Fibre AH.Fibre.Lane
variable {ι Y : Type} {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {v v' : Route X I A A'}
    {i j : ι} {l l' : Pick Y} {w : ι → Option Bool} {r : ι ≃ Y}
    {f₀ : ι → Route X I A A'} {S : Finset ι}

namespace Table
variable (M : Table δ A A' ι Y J J')
local notation "a₀" => M.a i l
local notation "a₁" => M.a' i l
local notation "x₀" => M.x i
local notation "W₀" => M.weight i l

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}
    {α γ κ κ' : Type} [Fintype α] [Fintype γ] [Fintype κ] [Fintype κ']
    [LinearOrder α] [LinearOrder γ]
    {G : α → Block X I n} {G' : γ → Block X I n} {j₁ : κ → α} {j₂ : κ' → γ}

omit [Fintype ι] [Fintype Y]

theorem write (hv : W₀ v ≠ 0) (ha : housed a₀ A δ T S₁ t β x₀ v.1.2.2.1)
    (hb : housed a₁ A' δ T S₂ t β v.1.2.1 v.1.2.2.2) :
    ∃! V : Finset (Block X I n), written a₀ a₁ A A' δ T S₁ S₂ t β x₀ v V := by
  obtain ⟨_,hz,hz',_⟩ := booked (ticket hv).1
  exact realize_both ha hb hz hz'

theorem read (hδ : Simple δ) (hd : Disjoint S₁ S₂) (hv : W₀ v ≠ 0) (hv' : W₀ v' ≠ 0)
    (ha : written a₀ a₁ A A' δ T S₁ S₂ t β x₀ v V)
    (hb : written a₀ a₁ A A' δ T S₁ S₂ t β x₀ v' V) : v = v' :=
  ha.recover hb hd hδ (M.supported hv).2.2.1 (M.supported hv').2.2.1
    (M.supported hv).2.2.2 (M.supported hv').2.2.2

end Table
end Passage
end AH.Census.Group.Heat.Motion
