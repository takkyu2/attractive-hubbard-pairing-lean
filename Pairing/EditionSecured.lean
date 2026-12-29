module

public import Pairing.SceneFunded
public import Pairing.EditionChoose
public import Pairing.EditionSupply
public import Pairing.EditionProbe
public import Pairing.EditionFits

/-! # A common family of classes for correlation and current estimates -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock QXY.Ray

variable {X I C J E Ω Λ : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {s : Scene C X I n} {z : Bool} {x : Ω} {k : Λ}
variable {key : Ω → Option Bool → Record X (side n) → Λ}
    {P : Ω → Record X (side n) → Prop} {T : Record X (side n)}
    {α : Mean Ω}

open Veil Deck.Layout
variable [Fintype Ω] [Fintype C] [Fintype E]
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ ρ' : C → C → ℕ}
    {b y c h₀ h₁ ε H ξ : ℝ} {N N' k₀ a : ℕ} {τ : Stamp (side n) (width X I)}
    {Z₀ : Record X (side n) × Ω → Finset C}
    {R : Type} {l : ℕ} [NeZero l] [Fintype R] [DecidableEq R] {σ : Ω → R → Fin l}
    {V : Veil.Gate.Draws l R (Record X (side n)) → Finset C}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)
namespace Edition

structure Secured [Fintype J] (D₀ : Edition C J Ω δ n t U μ β i₀)
    (u v : E → C) (p : Bool → X) (τ : Stamp (side n) (width X I)) (p₁ : Bool → C)
    (ρ ρ' : C → C → ℕ) (k₀ N N' : ℕ) (b y c H ξ : ℝ) : Prop where
  closed : D₀.singleClosed
  opened : D₀.singleOpen
  central : D₀.central p τ
  positive : 0 < D₀.stencil.album.mass
  half : 𝕫 / 2 ≤ D₀.stencil.album.mass
  ready : Nonempty (D₀.stencil.album.Fits u v p₁ ρ 3 k₀ N N' b y c ξ)
  marks : D₀.stencil.album.marks b c H ρ' (tighten (tighten ξ))

end Edition

end AH.Fibre.Lane
