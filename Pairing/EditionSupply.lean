module

public import Pairing.EditionLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combine local losses and inverse-test disclosures on a common finite sample space -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C J E Ω : Type} [Fintype X] [Fintype I] [AddCommGroup X]
    {δ : I → X} {n m : ℕ} {i₀ : I} {t U μ β : ℝ}
    {u v : E → C} {p : Bool → X} {p₁ : Bool → C} {ρ : C → C → ℕ}
    {B k N D a : ℕ} {b y c q η ξ ε : ℝ} {τ : Stamp (side n) (width X I)}
local notation "𝓜" => spacetime δ t U μ β i₀

variable [Fintype Ω]

namespace Edition

variable (D₀ : Edition C J Ω δ n t U μ β i₀) {j j' : J}
local notation "𝕎" => Edition.stencil D₀
local notation "𝕍" => Stencil.album 𝕎
local notation "𝕆" => Edition.coin D₀
local notation "𝕡" => Edition.prob D₀
local notation "𝔽" => Edition.closed D₀

local notation "𝕒" => Edition.singleClosed D₀

variable {v₀ : Fin (side n)}
local notation "𝕫" => Sweep.partition δ t U μ β i₀ (side n)

open Veil QXY.Ray
variable {α : Mean Ω} {P₀ : Mean (Record X (side n))} {H p₀ : ℝ}
local notation "𝕏" => Beacon.samples δ t U μ β i₀ (side n)
local notation "𝕮" => 0 < Cubic.Mass.total 𝕏

variable [Fintype J] {Z₀ : Record X (side n) × Ω → Finset C}

variable {R : Type} {l : ℕ} [NeZero l] [Fintype R] [DecidableEq R]
    {σ : Ω → R → Fin l} {V : Veil.Gate.Draws l R (Record X (side n)) → Finset C}

theorem certify (hs : 𝕒) (hα : ∀ x, 𝕡 x = Quotas.prob α x) (hz : 𝕮)
    (hm : 𝕫 / 2 ≤ (𝕍).mass) (hp : 0 ≤ p₀) (ht : fairTable α σ)
    (hl : Rare (mixLaw α ((𝕏).law hz)) ρ Z₀ (tighten (p₀/2)))
    (hr : Rare (Gate.choose ((𝕏).law hz) l R) ρ V (tighten (p₀/2)))
    (he : ∀ j (r : (D₀.scene j).L.Perm) (f : (D₀.scene j).L.Paths),
      (D₀.scene j).accepted r (shut _) f → (𝓜 (𝔽 j r f)).det ≠ 0 →
      ∀ o, o ∉ Z₀ (𝔽 j r f,𝕆 j) → o ∉ V (𝔽 j r f,σ (𝕆 j)) →
        H ≤ (D₀.scene j).tests.leftover b c r f o) :
    (𝕍).marks b c H ρ p₀ := by
  refine D₀.marks hs hα hz hm hp (hl.union (hr.withTable ht) (by positivity)) ?_
  intro j r f ha hd o ho
  exact he j r f ha hd o (fun h => ho (mem_union_left _ h))
    (fun h => ho (mem_union_right _ h))

end Edition

end AH.Fibre.Lane
