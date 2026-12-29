module

public import Pairing.ClockFence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sitewise first and last readings equal the instantaneous bin endpoint bits -/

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

variable {b b' : B} {u₀ : Fin (side n)} {l₀ : Steps w} {x₀ : X}
local notation "d₀" => orderAt A w z
local notation "b₀" => (fun b => Bin.first (A b))
local notation "B₀" => beforeBin A δ x w
local notation "w₀" => location A δ x w z
local notation "R₀" => Ribbon S A L

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}

open Fibre Fibre.Lane
variable {ι Ξ : Type} {o o' : ι} {ℓ : ι → Pick Ξ} {α : ι → X} {γ : Ξ → X}
    {parts : ι → Finset (Block X I n)}

variable {φ ψ : Node X I (side n) → ℝ}

local notation "𝐽" => site δ b₀ x w

variable {T₀ : Record X (side n)} {F₀ : Node X I (side n) → ℝ}
  {τ : Traffic B X} {τ' : Traffic C X} {q : Bool}
  {Z₀ : Finset ι} {track : ι → Route X I A A'} {layer : ι → Node X I (side n) → ℝ}

variable {i i' : ℕ} {b'₀ : Bin n} {c' d'₀ : J} {v₀ : Block X I n}

theorem copy.boundary (hc : 𝓒) (r : R₀) (hi : i < (A b).len) :
    (Lead T' (A b) x₀ i → Wire.pin (w₀ ((A b).stage i)) x₀ = Wire.pin (B₀ b) x₀) ∧
    (Tail T' (A b) x₀ i → Wire.pin (w₀ ((A b).stage i)) x₀ =
      Wire.pin (B₀ b + direction δ (w b)) x₀) := by
  have hh := r.where_in (i := b) hi
  rw [spot r z hh.1 hh.2]
  by_cases hb : w b = none
  · simp [hb,direction]
  by_cases hx : x₀ = B₀ b ∨ x₀ = B₀ b + direction δ (w b)
  · have hs := hc.bracket (i := i) hb hx
    rw [show d₀ b = ((A b).stage (z ⟨b,hb⟩)).val from move_time ⟨b,hb⟩]
    have hl : ((A b).stage (z ⟨b,hb⟩)).val < ((A b).stage i).val ↔
        ↑(z ⟨b,hb⟩) < i := (r.straight b).lt (z _).isLt hi
    constructor
    · intro h
      rw [ite_eq_right (mt hl.mp (not_lt_of_ge (hs.1 h)))]
    intro h
    rw [ite_eq_left (hl.mpr (hs.2 h))]
  push Not at hx
  split <;> simp [Wire.pin,hx.1,hx.2]

theorem copy.read_first (hc : 𝓒) (r : R₀) (hi : i < (A b).len)
    (h : Lead T' (A b) x₀ i) :
    Wire.pin (w₀ ((A b).stage i)) x₀ = Wire.pin (𝐽 (A b).first) x₀ := by
  rw [(hc.boundary r hi).1 h,← as_bin]
  rfl

theorem copy.read_last (hc : 𝓒) (r : R₀) (hi : i < (A b).len)
    (h : Tail T' (A b) x₀ i) :
    Wire.pin (w₀ ((A b).stage i)) x₀ = Wire.pin (𝐽 ((A b).first+1)) x₀ := by
  rw [(hc.boundary r hi).2 h,site_step (rank_first r),as_bin]

end Passage
end AH.Census.Group.Heat.Motion
