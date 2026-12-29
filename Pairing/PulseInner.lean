module

public import Pairing.PulseIncluded
public import Pairing.EndsOutcome
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local coverage and matched static prices on both sides of a change -/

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
local notation "𝓒" => Set.range (position M A)

local notation "z₀" => (Finset.card (occupiedSteps T) ≤ L)

variable {J C B : Type} {e : J ↪ X} {F : J → C} {c : C}
  {D : B → Bin n} {S : Finset (Coord n)} {K K' h : ℕ}

variable {b b' : Bin n} {j k j' k' : J} {i i' : ℕ} {z' : Block X I n}
local notation "Λ₂" => lines δ t U μ β T'

variable {η : ℝ}

variable {κ κ' ρ α : Type} [Fintype σ] [Fintype τ] {r : κ → σ} {r' : κ' → τ}
  {V V' : Finset (Block X I n)} {q : ℝ}
local notation "𝓡" => ordinary A r

variable {ι : Type} {base : Finset (Block X I n)} {parts : ι → Finset (Block X I n)}
  {Z : Finset ι} {o : ι} {q' E E₁ E₂ F₁ F₂ l₁ l₂ : ℝ} {N : ℕ} {P : Finset X}
  {S' : Finset (Coord n)}

variable {G : Finset (Strip X I (side n))} {a f : κ → Strip X I (side n)}
  {s' d' : Strip X I (side n)}

variable {a' f' : κ' → Strip X I (side n)}

variable {T₀ : Record X (side n)} {χ : Node X I (side n) → ℝ}
  {k₀ : ℕ}

variable {u₁ v₁ : κ → Node X I (side n)} {D₁ D₂ : Ends (Node X I (side n))}
  {R₀ : ℝ}

variable {w w' : Node X I (side n)}
  {m : ℕ}

variable {l₀ l₁ : Included D₁ G → Strip X I (side n)}
  {l₂ l₃ : Included D₂ G → Strip X I (side n)}
local notation "𝓩" => array T G V l₀ l₁
local notation "𝓩₂" => array T' G V' l₂ l₃
local notation "𝓡₀" => origin Λ 𝓩
local notation "𝓒₀" => position Λ 𝓩
local notation "𝓡₃" => origin Λ₂ 𝓩₂
local notation "𝓒₃" => position Λ₂ 𝓩₂

variable {S₀ : Finset (Beacon.Label m X)} {dist : Beacon.Label m X → Beacon.Label m X → ℕ}
  {k₁ : ℕ}

namespace InteriorMove

variable (g : InteriorMove δ t U μ β T₀ T G V D₁ l₀ l₁ L)
include g

theorem buffer (hp : ∀ u, ∀ z ∈ S₀, dist (Beacon.labelAt m k₀ u) z < 4096 → through G u) :
    Beacon.Insulated dist S₀ k₀ 𝓡₀ 𝓒₀ :=
  fun _ _ hz hd => g.use.build.inside (hp _ _ hz hd)

theorem short (hs : ∀ s ∈ G, (track T₀ s).card ≤ 4*L) : Photo.short T 𝓩 L := by
  rintro (z|i) <;> rw [← g.use.clock.foot_eq]
  · change (foot I T₀ (.quiet z.val.1 z.val.2)).card ≤ 4*L
    rw [← track_le]
    exact hs _ z.property.1
  exact g.use.limit i

variable (g' : InteriorMove δ t U μ β T₀ T' G V' D₂ l₂ l₃ L)
include g'

theorem clock : sameClock T T' :=
  fun u x => (g.use.clock u x).symm.trans (g'.use.clock u x)

theorem equal (hp : deep δ T 𝓡₀ 𝓒₀ L k₁ χ) (he : changesIn I T T' χ) :
    Set.range 𝓡₀ = Set.range 𝓡₃ ∧ Set.range 𝓒₀ = Set.range 𝓒₃ ∧ deep δ T' 𝓡₃ 𝓒₃ L k₁ χ :=
  retile g.use.build.tiled g'.use.build.tiled hp (g.clock g') he
    fun s => (g.use.build.legs s).trans (g'.use.build.legs s).symm

theorem match_cost (hp : deep δ T 𝓡₀ 𝓒₀ L k₁ χ) (he : changesIn I T T' χ)
    (hs : ∀ s ∈ G, (track T₀ s).card ≤ 4*L) (ht : z₀) (hl : 0 < L) :
    Photo.Matched δ T T' Λ Λ₂ 𝓩 𝓩₂ L :=
  Photo.matched g.use.build.tiled g'.use.build.tiled (g.short hs) (g'.short hs) ht hl
    (g.clock g') (g.use.build.columns g'.use.build) he hp

end InteriorMove

end Pulse
end AH.Census.Group
