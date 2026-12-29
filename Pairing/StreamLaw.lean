module

public import Pairing.StreamRestrict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single background equation for every partial placement in the same local region -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open GibbsTrace Records Sweep Wick.Clock Sweep.Panel Wick.Clock.ArrayCore

namespace Pulse

variable {n : ℕ} {X I σ τ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {T T' : Record X (side n)} {A : σ → Block X I n} {A' : τ → Block X I n}
  {M M' : SqR (Node X I (side n))} {z : Block X I n}
  {δ : I → X} {s d : Strip X I (side n)} {x y : X} {p q : Bool}
  {u v : Fin (side n)} {L : ℕ} {t U μ β ν : ℝ}
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}
local notation "𝓡" => ordinary A r

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}
local notation "A₀" => C₀.links ℓ Z
local notation "A₁" => C₀.links ℓ ∅
local notation "D₁" => D₀.links ℓ Z
local notation "𝓥" => joinMoves base parts Z

local notation "τₛ" => balance 𝓥 (Ends.row A₀) (Ends.col A₀) s
local notation "τ₀" => balance base (Ends.row A₁) (Ends.col A₁) s

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

local notation "𝓡₁" => rider D₀ ℓ parts
local notation "𝓗" => overlay F₀ 𝓡₁ Z
local notation "𝓚" => paint I T₀ 𝓗

variable {E₀ : Ends (Node X I (side n))} {u₀ v₀ : Ends.idx E₀ → Strip X I (side n)}

local notation "V₀" => trim G 𝓥
local notation "υ₀" => (fun i : Included D₁ G => Ends.row A₀ (Subtype.val i))
local notation "υ₁" => (fun i : Included D₁ G => Ends.col A₀ (Subtype.val i))
local notation "ω" => balance V₀ υ₀ υ₁ s
local notation "g₁" => Assembly 𝓚 G V₀ υ₀ υ₁
local notation "g₂" => Providers G V₀ υ₀ υ₁

variable [Fintype ι]

structure Usable (I : Type) [Fintype I] (T : Record X (side n))
    (G : Finset (Strip X I (side n))) (C : Socket ι Ω (Strip X I (side n)))
    (D : Socket ι Ω (Node X I (side n))) (ℓ : ι → Pick Ω)
    (base : Finset (Block X I n)) (parts : ι → Finset (Block X I n))
    (F : Node X I (side n) → ℝ) (Z : Finset ι) : Prop where
  ends : Sockets I T C D
  outer : ∀ i, edge G ((D.links ℓ Z).row i) → (D.links ℓ Z).col i ∈ covered G
  gaps : ∀ s ∈ G, uncolored I T s
  disjoint : separate base parts Z
  windows : ∀ i ∈ Z, ∀ z ∈ parts i, Common I T z
  clear : Clear I T F (rider D ℓ parts) Z

namespace Usable
variable (g : Usable I T₀ G C₀ D₀ ℓ base parts F₀ Z)
include g

theorem cut (hs : s ∈ G) : ω = τₛ :=
  restrict_balance (fun i => (g.ends.ends i).1) (fun i => (g.ends.ends i).2) g.outer hs

theorem baseline (hs : s ∈ G) :
    gradient 𝓗 s = ω ↔ gradient F₀ s = τ₀ := by
  rw [g.cut hs]
  exact placed_iff g.disjoint fun i hi => g.ends.effect (g.gaps s hs) (g.windows i hi)

theorem produce (hm : g₂) (hb : ∀ s ∈ G, gradient F₀ s = balance base (A₁).row (A₁).col s) :
    g₁ :=
  hm.produce g.gaps g.clear.bits fun s hs => (g.baseline hs).mpr (hb s hs)

theorem remove (ha : g₁) (hs : s ∈ G) : gradient F₀ s = τ₀ :=
  (g.baseline hs).mp (ha.conservation (paint_pins g.clear.bits) hs)

end Usable

end Pulse
end AH.Census.Group
