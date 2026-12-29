module

public import Pairing.EndsApart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No independent assumptions on counts, the simultaneous edit or vanishing blocks -/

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

set_option maxHeartbeats 920000 in
theorem separated_price (hc : C.valid A) (hd : D.valid A') (he : E.valid A₂) (hf : F.valid A₃)
    (hx : (S.card:ℝ) ≤ Y) (hz : (B.card:ℝ) ≤ Y)
    (hs : ∀ x, touches k u v S x → ∀ y, touches k r₀ c₀ B y → s < d x y)
    (hp : ∀ᶠ a : ℝ in atTop,
      Lookout δ t β b Y k d T (P₀ a) (P₁ a) u v u' v' χ S ∧
      Lookout δ t β b Y k d T (P₀ a) (P₂ a) r₀ c₀ r₁ c₁ ψ B ∧
      Ends.unchangedOff (P₁ a) (P₃ a) r₀ ∧ Ends.unchangedOff (P₂ a) (P₃ a) u) :
    |Real.log (F.value A₃) - Real.log (D.value A') - Real.log (E.value A₂) +
      Real.log (C.value A)| ≤ 1/Y^800/b^(s+1) := by
  have h : ∀ᶠ a in atTop, |Real.log ((P₃ a).det^2) - Real.log ((P₁ a).det^2) -
      Real.log ((P₂ a).det^2) + Real.log ((P₀ a).det^2)| ≤ 1/Y^800/b^(s+1) := by
    filter_upwards [hp] with a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
    have hr := h₁.detached h₂ (fun x h h' => by
      have hi := hs x h x h'
      rw [h₁.grid.self] at hi
      omega)
    have hm := Ends.parallelogram hr.rows h₁.cover.rows h₂.cover.rows h₃ h₄
    exact h₁.mixed h₂ hr hm hx hz (fun x hu y hv => hs x (.inl hu) y (.inl hv))
  exact Ends.mixed hc hd he hf (Ends.degree hc hd he hf h) h

end AH.Sweep.Beacon
