module

public import Pairing.BalEnd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Single-edit cost with an arbitrary common number of external forced rows -/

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

private theorem take_price {x y l r u v X Z c e f g : ℝ}
    (h : |(y-r)-(x-l)| ≤ g) (hl : |l-u-X| ≤ e) (hr : |r-v-Z| ≤ f) :
    |((y-(v+c))-(x-(u+c))) - (Z-X)| ≤ e+f+g := by
  rw [abs_le] at h hl hr ⊢
  constructor <;> linarith

theorem end_single {X₀ X₁ e f : ℝ} {p q r : ℕ}
    (hc : C.valid A) (hd : D.valid A')
    (hn : C.count = p + r) (hn' : D.count = q + r)
    (hp : ∀ᶠ a : ℝ in atTop,
      Lookout δ t β b Y k d T (P₀ a) (P₁ a) u v u' v' χ S ∧
      |Real.log ((P₀ a).submatrix u v).det - p * Real.log a - X₀| ≤ e ∧
      |Real.log ((P₁ a).submatrix u' v').det - q * Real.log a - X₁| ≤ f) :
    |(Real.log (D.value A') - Real.log (C.value A)) - 2*(X₁-X₀)| ≤
      2*(e+f+((S.card:ℝ)/Y^800)/2) := by
  apply Ends.single hc hd
  filter_upwards [hp] with a ha
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have hh := h₁.exterior.2
  unfold exteriorLog at hh
  change |((Real.log (P₁ a).det - (D.count:ℝ)*Real.log a) -
    (Real.log (P₀ a).det - (C.count:ℝ)*Real.log a)) - _| ≤ _
  rw [hn,hn',Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact take_price hh h₂ h₃

end AH.Sweep.Beacon
