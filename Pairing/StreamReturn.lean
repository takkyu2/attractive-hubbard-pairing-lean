module

public import Pairing.StreamLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restoring a subset with a new terminal assignment from an arbitrary accepted full record -/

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
local notation "Λ" => lines δ t U μ β T
local notation "d₀" => Fintype.card I

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}

variable {η : ℝ}
local notation "Y" => dilate t U

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)}
local notation "𝓡" => ordinary A r

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}
local notation "𝓛" => live V a f

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}
local notation "Λ₀" => lines δ t U μ β T₀

variable {F₀ F₁ F₂ : Node X I (side n) → ℝ}
  {w₀ w₁ : Node X I (side n)}

variable {s₀ d₀' : Strip X I (side n)}

variable {layer : ι → Node X I (side n) → ℝ} {Z' : Finset ι}
local notation "𝓞" => overlay F₀ layer Z
local notation "𝓣" => paint I T₀ 𝓞

open Fibre Fibre.Lane
variable {Ω : Type} {ℓ ℓ' : ι → Pick Ω} {g₀ : ι ≃ Ω} {y₀ : ι → Option Bool}
  {C₀ : Socket ι Ω (Strip X I (side n))} {D₀ : Socket ι Ω (Node X I (side n))}
local notation "A₀" => C₀.links ℓ Z
local notation "A₁" => C₀.links ℓ ∅
local notation "D₁" => D₀.links ℓ Z
local notation "𝓥" => joinMoves base parts Z

local notation "ℓ₀" => Fibre.line g₀ y₀

variable {t₀ t₁ : Stamp (side n) (Sweep.width X I)}

local notation "𝓡₁" => rider D₀ ℓ parts
local notation "𝓗" => overlay F₀ 𝓡₁ Z
local notation "𝓚" => paint I T₀ 𝓗

variable {E₀ : Ends (Node X I (side n))} {u₀ v₀ : Ends.idx E₀ → Strip X I (side n)}

local notation "V₀" => trim G 𝓥
local notation "υ₀" => (fun i : Included D₁ G => Ends.row A₀ (Subtype.val i))
local notation "υ₁" => (fun i : Included D₁ G => Ends.col A₀ (Subtype.val i))
local notation "𝓛₀" => live V₀ υ₀ υ₁
local notation "g₁" => Assembly 𝓚 G V₀ υ₀ υ₁
local notation "g₂" => Providers G V₀ υ₀ υ₁

variable {g₁' : ι ≃ Ω} {y₁ : ι → Option Bool} {orig : ι → Finset (Block X I n)}
local notation "ℓ₁" => Fibre.line g₁' y₁
local notation "b₁" => Usable I T₀ G C₀ D₀ ℓ base parts F₀ Z
local notation "h₈" => InteriorMove δ t U μ β T₀ 𝓚 G V₀ D₁ υ₀ υ₁ L
local notation "g₀'" => Usable I T₀ G C₀ D₀ ℓ₁ base orig F₀ univ
local notation "A₃" => C₀.links ℓ₁ univ
local notation "D₃" => D₀.links ℓ₁ univ
local notation "υ₃" => (fun i : Included D₃ G => Ends.row A₃ (Subtype.val i))
local notation "υ₄" => (fun i : Included D₃ G => Ends.col A₃ (Subtype.val i))
local notation "𝓣₃" => paint I T₀ (overlay F₀ (rider D₀ ℓ₁ orig) univ)
local notation "g₃" => Assembly 𝓣₃ G (trim G (joinMoves base orig univ)) υ₃ υ₄

variable [Fintype ι]

theorem Usable.assemble (g : b₁) (hm : g₂)
    (hb : ∀ s ∈ G, gradient F₀ s = balance base (A₁).row (A₁).col s)
    (hr : ∀ i j s d s' d', 𝓛₀ i = .move s d → 𝓛₀ j = .move s' d' →
      i ≠ j ∨ i ∈ Set.range Sum.inr → unlinkable δ T₀ s d')
    (hl : ∀ i, (foot I T₀ (𝓛₀ i)).card ≤ 4*L)
    (hq : ∀ z ∈ V₀, Piece.regular (Y^51) (z.tile Λ₀)) : h₈ := by
  refine ⟨⟨paint_clock,g.produce hm hb,?_,?_,hr,hl,hq⟩,g.outer⟩
  · exact fun i => ((g.ends.ends i.val).1).2
  exact fun i => ((g.ends.ends i.val).2).2

variable [Fintype Ω]

theorem Usable.transfer (g : g₀') (ha : g₃) (hs : s ∈ G) :
    gradient F₀ s = balance base (C₀.links ℓ₀ ∅).row (C₀.links ℓ₀ ∅).col s := by
  rw [g.remove ha hs,base_net,base_net]

set_option maxHeartbeats 600000 in
theorem Usable.restore (g : g₀') (ha : g₃)
    (h : Usable I T₀ G C₀ D₀ ℓ₀ base parts F₀ Z)
    (hm : g₂)
    (hr : ∀ i j s d s' d', 𝓛₀ i = .move s d → 𝓛₀ j = .move s' d' →
      i ≠ j ∨ i ∈ Set.range Sum.inr → unlinkable δ T₀ s d')
    (hl : ∀ i, (foot I T₀ (𝓛₀ i)).card ≤ 4*L)
    (hq : ∀ z ∈ V₀, Piece.regular (Y^51) (z.tile Λ₀))
    (he : ℓ = ℓ₀) : h₈ := by
  subst ℓ
  exact h.assemble hm (fun _ hs => g.transfer ha hs) hr hl hq

end Pulse
end AH.Census.Group
