module

public import Pairing.ScopePaint
public import Pairing.MeterImpact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance from every accessed label to an origin that may differ -/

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

variable [Fintype ι] [Fintype Y]

open Wick.Clock.ArrayCore
variable {T T' : Record X (side n)} {V : Finset (Block X I n)} {S₁ S₂ : Finset (Coord n)}
    {t U μ β E E₁ E₂ l₁ l₂ : ℝ} {h R : ℕ} {P₀ : Finset X}

open Pulse
variable {w' : ι → Option Bool} {r' : ι ≃ Y} {f₁ : ι → Route X I A A'}
  {base₀ : Finset (Block X I n)} {L₀ L₁ : ι → Pick Y}

namespace Recorder
variable {M} (g : Recorder M T S₁ S₂ t β)

variable {C₀ : Socket ι Y (Strip X I (side n))} {D₁ : Socket ι Y (Node X I (side n))}
    {stock₀ : Finset (Strip X I (side n))} {φ : Node X I (side n) → ℝ}

variable {τ₀ τ₁ τ₂ : Stamp (side n) (Sweep.width X I)}
    {τ : Traffic B X} {τ' : Traffic C X} {a : Dial n X J} {z : Word B I}

variable {G : Finset (Strip X I (side n))} {i₀ : I}

variable {G₁ G₂ : Finset (Strip X I (side n))} {q₃ q₂ : Block X I n}
    {s₀ s₁ s₂ : Strip X I (side n)} {D₃ : Ends (Strip X I (side n))}
    {D₂ : Ends (Node X I (side n))} {w₀ : Node X I (side n)}

variable {Ω : Type} {π : X → Ω} {ρ : Ω → Ω → ℕ} {r₁ r₂ r₃ r₄ : ℕ} {o : Ω}

variable [Fintype J] [Fintype J'] {K : ℕ}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {blocks : κ → Block X I n}
  {blocks' : κ' → Block X I n} {H₀ H₁ : GibbsTrace.SqR (Node X I (side n))}

variable {Y₇ : Finset (Coord m)} {Y₈ Y₉ : Finset (Beacon.Label m X)}
  {k₀ : ℕ} {p₀ : Bool → Beacon.Label m X} {a₀₀ : ℝ}

variable {l₀ : ℕ} {grid₀ : Spectral.Grid δ (side l₀)} {z₀ z₁ : Beacon.Label m X}

variable {Y₅ : Finset (Coord m)} {Q₇ : Finset (Coord n)}
    {u₇ v₇ : κ → Strip X I (side n)} {b₇ H₇ : ℝ}
local notation "𝙰" => Pulse.array T' G V u₇ v₇
local notation "𝙱" => lines δ t U μ β T'
local notation "𝙲" => origin 𝙱 𝙰
local notation "𝙳" => position 𝙱 𝙰

open Filter
local notation "𝙇" => (r₂+(2*r₁+1))

variable {u₆ v₆ : κ → Node X I (side n)} {u₈ v₈ : κ' → Node X I (side n)}
  {S₆ : Finset ι}

variable {d₇ d₈ : ℕ}

variable {board : Cells ι Y Ω}

local notation "𝝤" => S₆.biUnion (fun j => labels Y₅ π ρ (π (M.x j)) (𝙇+1))


omit [Fintype J] [Fintype J'] [Fintype Y] [Fintype ι]
  [Fintype B] [Fintype C] [Nonempty J] [Nonempty J'] in
theorem scope_zone (hd : Veil.Measure ρ) (h : Assembly T' G V u₇ v₇) (hr : (∀ s ∈ G, ∃ i ∈ S₆, ρ (π (M.x i)) (π (Span.site s)) ≤ 𝙇)) :
    (∀ z ∈ Beacon.zoneOf m k₀ 𝝤 𝙲 𝙳, ∃ i ∈ S₆, ρ (π (Prod.snd z)) (π (M.x i)) ≤ 𝙇+1) := by
  have hh (x : Node X I (side n)) (s : Strip X I (side n)) (hs : s ∈ G) (he : s.site = x.2) :
      ∃ i ∈ S₆, ρ (π x.2) (π (M.x i)) ≤ 𝙇+1 := by
    obtain ⟨i,hi,hf⟩ := hr s hs
    refine ⟨i,hi,?_⟩
    rw [hd.symm,← he]
    exact hf.trans (Nat.le_add_right ..)
  intro z hz
  rcases mem_union.mp hz with h'|h'
  · rcases mem_union.mp h' with h'|h'
    · obtain ⟨i,hi,hz⟩ := mem_biUnion.mp h'
      exact ⟨i,hi,(hd.symm _ _).le.trans (mem_filter.mp (mem_product.mp hz).2).2⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    have hi : 𝙲 i ∈ Set.range 𝙲 := ⟨i,rfl⟩
    obtain ⟨s,hs,he,_⟩ := h.outside hi
    exact hh _ _ hs he
  obtain ⟨i,_,rfl⟩ := mem_image.mp h'
  have hi : 𝙳 i ∈ Set.range 𝙳 := ⟨i,rfl⟩
  rw [h.cols] at hi
  obtain ⟨s,hs,he⟩ := hi
  exact hh _ _ hs (holds_iff.mp he).1

end Recorder

end Table
end Passage
end AH.Census.Group.Heat.Motion
