module

public import Pairing.BalTwo
public import Pairing.EndsPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mixed bound on the actual forced determinants -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel Filter Topology

variable {N n m l k L a : ℕ}
  {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  {δ : I → X} {t U μ β b q : ℝ} {i : I} (g : Grid δ (side l))
  {d : Label m X → Label m X → ℕ} {T T' : Record X (side n)}
  {x y : Label m X} {r : Bond m X}
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

variable {A A' : Board X I n} {w : Bool × Bool × Bool}

variable {Y : ℝ}

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "P₀" => dialPad f t β m k T
local notation "P₁" => dialPad h t β m k T
local notation "th" => (h = head δ ∨ h = tail δ)

open Wick.Clock
variable {C D E F : Ends (Point X I (side n))}
  {A₂ A₃ : Board X I n} {ψ : Point X I (side n) → ℝ}
  {B : Finset (Label m X)} {s : ℕ}
  {ξ ζ : Type} [Fintype ξ] [Fintype ζ] [DecidableEq ξ] [DecidableEq ζ]
    {r₀ c₀ : ξ → Point X I (side n)} {r₁ c₁ : ζ → Point X I (side n)}
local notation "P₀" => Ends.put C A
local notation "P₁" => Ends.put D A'
local notation "P₂" => Ends.put E A₂
local notation "P₃" => Ends.put F A₃

set_option maxHeartbeats 800000 in
theorem end_mixed (hc : C.valid A) (hd : D.valid A') (he : E.valid A₂) (hf : F.valid A₃)
    (hn : F.count + C.count = D.count + E.count)
    (hx : (S.card:ℝ) ≤ Y) (hz : (B.card:ℝ) ≤ Y)
    (hs : ∀ x ∈ S, ∀ y ∈ B, s ≤ d x y)
    (hp : ∀ᶠ a : ℝ in atTop,
      Lookout δ t β b Y k d T (P₀ a) (P₁ a) u v u' v' χ S ∧
      Lookout δ t β b Y k d T (P₀ a) (P₂ a) r₀ c₀ r₁ c₁ ψ B ∧
      Patch.Detached (P₀ a) u v r₀ c₀ ∧ P₃ a = P₁ a + P₂ a - P₀ a) :
    |Real.log (F.value A₃) - Real.log (D.value A') - Real.log (E.value A₂) +
      Real.log (C.value A)| ≤ 1/Y^800/b^s := by
  refine Ends.mixed hc hd he hf hn ?_
  filter_upwards [hp] with a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
  exact h₁.mixed h₂ h₃ h₄ hx hz hs

end AH.Sweep.Beacon
