module

public import Pairing.SeasonMap
public import Pairing.CorridorReady
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The realized two subintervals have the required order, mesh and heat time -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]

open Census.Group.Heat
variable {K j : ℕ} {S : Finset C} {H : ℝ} [NeZero w]
local notation "𝑑₄" => Fintype.card I

open Census.Group Records Sweep
variable {l : ℕ} (G : Spectral.Grid δ (AH.side l)) {a : ℕ}

variable {m' k' d₀ r₀ : ℕ} {u : ↥S → ℕ}

variable {Z : Type} [Fintype Z] {n' l' M A₀ A₁ L' h' : ℕ} {i : I}
    {E D₀ q p t U μ β ν η : ℝ} {D : Z → Bin n'}
    {S₀ P : Finset (AH.Coord n')} {V : Finset (Fin (AH.side n'))}
    {T : Record X (AH.side n')}
local notation "τ₆" => (β*scale t U)

variable {b₁ b₂ : Z} {s₁ s₂ z₀ u₁ u₂ : Fin (AH.side n')} {Z₁ : ℕ}
    {R₀ b' : ℝ}

variable {p₀ : ℕ} {F : Trio n' p₀} {j₁ j₂ k₁ k₂ : Fin p₀}
local notation "𝒟₉" => F.bins

open Wick.Clock Collection

variable {b₀ K₀ : ℕ}

open Filter Topology
variable {A' q' W' : ℕ} {ξ : ℝ}
local notation "𝘌₀" => (Trio.schedule A')
local notation "𝘌₁" => (Trio.runLength A' + 1)
local notation "𝘌₃" => (Trio.bottom q' W')
local notation "𝘌₅" => (widthBound 𝑑₄ w (r+pad m+1) + 𝘌₁)

variable {v K₃ : ℝ}

variable {N : ℕ}
local notation "𝘍₇" => (F.Timing δ t U μ β ν η 𝘌₀ 𝘌₃ 8 256 j₁ j₂ K L' h' 300 m' k' 𝘌₅)

variable {a' : ℕ} (𝕍 : Trio.Views F j₁ j₂ k' A' a')

open Census.Group.Excess
variable (ha : F.Aligned A' K q' W' m' k') {σ b₄ π₄ ρ₄ : ℝ}
    {E₄ : Finset (Record X (AH.side n'))}
local notation "𝘑₆" => (ha.partition (Trio.flank_eq 𝕍.room))
local notation "𝘑₇" => (Heat.Windows.first 𝘑₆)
local notation "𝘑₈" => (Heat.Windows.second 𝘑₆)
local notation "𝘒₁" => (fun j => Bin.first (F.bins (𝘑₇ j)))
local notation "𝘒₂" => (fun j => Bin.first (F.bins (𝘑₈ j)))
local notation "𝘒₃" => (Heat.ticks 𝒟₉ τ₆)

variable {ℓ₄ : ℕ} {κ₄ : ℝ}

open Thinning

open Census.Face

variable [NeZero (cell K₃ ν)]

variable {Λ₇ : Type} {ξ₇ : Mean Λ₇} {α₇ : Λ₇ → X → Bool} {χ₇ : Λ₇}

variable {kind : CheckKind} {E₇ : ℝ} {P₇ : C → Finset X}

variable {D₈ : ℝ} {u₈ : ℕ}

variable {p₈ : ℝ}

variable {C₈ : ℝ}

variable {u₉ : Bool × Bool} {b₉ : C → X}

variable {ι₈ : Type} [Fintype ι₈] {x₈ : ι₈ ↪ X} {Z₈ : ℝ}

variable {q₉ : ℝ}

open Heat.Motion.Passage
variable {τ₇ : Stamp (AH.side n') (Sweep.width X I)}

variable {κ₉ Ω₉ : Type} [Fintype κ₉] [Fintype Ω₉]
    {r₉ : κ₉ ≃ Ω₉} {j₉ : κ₉} {α₉ : κ₉ → X} {γ₉ : Ω₉ → X}
    {p₉ : Bool → X} {c₉ : κ₉ → C}

open Census.Group.Heat.Motion.Passage.Table.Recorder
variable {r₇ : ℕ} {v₇ : AH.Coord m'}

open Wick.Clock Wick.Clock.ArrayCore
variable {s₇ : Strip X I (AH.side n')} {E₉ : Finset X}

variable {J₇ J₈ : Type}

variable {C₇ : Finset C} {V₇ : X → Prop}

variable {H₈ : ℝ} {r₈ : ℕ}
local notation "𝘱₅" => (𝘒₃ ∘ 𝘑₇)
local notation "𝘱₆" => (𝘒₃ ∘ 𝘑₈)

open AH.Fibre AH.Fibre.Lane
variable {w₈ : ℕ} {a₉ : Pick Ω₉} {e₈ : κ₉ → ((Fin ((budget (Fintype.card I) w ((r+pad m+1+1)))))) ↪ X}

variable [Fintype C] (h₉ : ((Run G A i K₃ v b₄ q p H ν σ t U μ β η r m w a' A' K q' W' m' n' k' L' h')))

local notation "𝘺₉" => (2*⌊σ⌋₊ < AH.side l)

variable {ε₉ : ℝ} {k₉ : ℕ}
local notation "𝘻₀" => (IntervalCheck (AH.side l) 𝘒₁ 𝘱₅ σ H₈ η)
local notation "𝘻₁" => (IntervalCheck (AH.side l) 𝘒₂ 𝘱₆ σ H₈ η)
local notation "𝘻₂" => (2*(H₈*σ) ≤ AH.side l)
local notation "𝘻₃" => ((4/3)/(q':ℝ) ≤ η)

omit [NeZero w] [NeZero (cell K₃ ν)] in
theorem first_injective (hh : Ribbon S₀ D L') : Injective (fun b => Bin.first (D b)) := by
  intro i j he
  by_contra hij
  have hv := hh.pos
  have hl (k) : 0 < (D k).len := by have := hh.long k; omega
  have hw : (D i).stage 0 = (D j).stage 0 := Fin.ext he
  exact disjoint_left.mp (hh.fill.1.dis i j hij) ((D i).slot_mem (hl i))
    (by rw [Bin.slot_val,hw,← Bin.slot_val]; exact (D j).slot_mem (hl j))

omit [NeZero (cell K₃ ν)] in
include h₉ in
theorem Run.intervals (hc : 𝘍₇) (hL : 𝘻₂) (hq : 𝘻₃) : 𝘻₀ ∧ 𝘻₁ ∧ 𝘺₉ := by
  have ht : 0 ≤ τ₆ := by
    have := h₉.conditions.hop
    have := h₉.conditions.pair
    have := h₉.conditions.temp
    unfold AH.scale
    positivity
  have hh (x) := (ha.ticks_le ht h₉.conditions.fast x).trans hq
  have hp := Run.physical_ticks (F := F) A G h₉
  obtain ⟨g₂,g₃,_⟩ := Run.serial A G 𝕍 ha h₉ hc
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := A.periods_run G 𝕍 ha h₉
  have he : (4:ℝ)*w ≤ AH.side l := by exact_mod_cast h₉.enough
  have hw := h₉.season.small
  have hs : σ ≤ AH.side l := by linarith only [hw,he,h₉.season.large]
  exact ⟨⟨hs,hL,first_injective g₂.ribbon,fun _ => hp _,fun _ => hh _,h₁,h₂⟩,
    ⟨hs,hL,first_injective g₃.ribbon,fun _ => hp _,fun _ => hh _,h₃,h₄⟩,
    by exact_mod_cast (show (2:ℝ)*⌊σ⌋₊ < AH.side l from by
      linarith only [Nat.floor_le (show 0 ≤ σ by linarith only [h₉.season.large]),he,hw,
        h₉.season.large])⟩

end Atlas

end AH.Mosaic
