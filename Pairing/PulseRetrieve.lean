module

public import Pairing.PulseWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The word is independent of the sites used to scan a fixed collection of tiles -/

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

variable {n : ℕ} {A : B → Bin n} {A' : C → Bin n}
    [Nonempty J] [Nonempty J'] {a : Dial n X J} {a' : Dial n X J'}
    {w : Word B I} {w' : Word C I}

open Pulse
variable {T T' : Record X (side n)} {V V' : Finset (Block X I n)}
    {t U μ β : ℝ} {h : ℕ} {S S' : Finset (Coord n)}
    {j : J ↪ X} {j' : J' ↪ X}
    {g : Steps w → Block X I n} {z : Slots A w}
    {G : Type} {F : J → G} {c₀ : G}

variable {v : Route X I A A'}

local notation "𝓒" => copy a A δ T' S t β x w z V
variable {y₁ : X} {u₁ : Word B I} {z₁ : Slots A u₁} {v' : Route X I A A'}

def retrieved (δ : I → X) (A : B → Bin n) (V : Finset (Block X I n)) : Word B I :=
  fun b => if h : ∃ q, ∃ z ∈ V, (∃ v, z.lower.lo = pinSlot X I v ∧
    Wire.zIndex n v ∈ (A b).indices) ∧ z.leaves.2 = near δ z.enters.2 q then some h.choose else none

theorem copy.retrieved (hc : 𝓒) (hs : Simple δ) : Passage.retrieved δ A V = w := by
  funext b
  unfold Passage.retrieved
  split
  next h => exact ((hc.read hs b h.choose).mpr h.choose_spec).symm
  next h =>
    cases he : w b with
    | none => rfl
    | some q => exact (h ⟨q,(hc.read hs b q).mp he⟩).elim

end Passage
end AH.Census.Group.Heat.Motion
