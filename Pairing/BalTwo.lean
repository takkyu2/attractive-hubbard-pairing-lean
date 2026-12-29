module

public import Pairing.BalRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two local edits separated by a gap in the physical read metric -/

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
local notation "th" => (h = head δ ∨ h = tail δ)

variable {B : Finset (Label m X)} {s : ℕ}

variable (G : Lookout δ t β b Y k d T A A' u v u' v' χ S)

variable {ξ ζ : Type} [Fintype ξ] [Fintype ζ] [DecidableEq ξ] [DecidableEq ζ]
    {r₀ c₀ : ξ → Point X I (side n)} {r₁ c₁ : ζ → Point X I (side n)}
    {A₂ A₃ : Board X I n} {ψ : Point X I (side n) → ℝ}
variable (D : Lookout δ t β b Y k d T A A₂ r₀ c₀ r₁ c₁ ψ B)

include G D
set_option maxHeartbeats 720000 in
theorem Lookout.mixed (hr : Detached A u v r₀ c₀) (hh : A₃ = A' + A₂ - A)
    (hx : (S.card:ℝ) ≤ Y) (hz : (B.card:ℝ) ≤ Y)
    (hs : ∀ x ∈ S, ∀ y ∈ B, s ≤ d x y) :
    |Real.log (A₃.det^2) - Real.log (A'.det^2) - Real.log (A₂.det^2) + Real.log (A.det^2)| ≤
      1/Y^800/b^s := by
  have hv : ∀ y ∈ B, ∀ x ∈ S, s ≤ d y x :=
    fun y hy x hx' => (G.grid.swap x y) ▸ hs x hx' y hy
  have ht := G.ht
  have hβ := G.hβ
  obtain ⟨_,_,h₁,h₂⟩ := G.ready
  obtain ⟨hu,hv',hw⟩ := two_room G.hy h₁ h₂ G.hb s
  refine le_trans ?_ hw
  exact hr.mixed G.cover D.cover G.old G.new D.old D.new G.regular hh G.shade D.shade
    (across_pos fun _ => (edgeMeasure_contact ht hβ _ _).nn)
    (across_pos fun _ => (edgeMeasure_contact ht hβ _ _).nn)
    (across_pos fun _ => (edgeMeasure_contact ht hβ _ _).nn)
    (across_pos fun _ => (edgeMeasure_contact ht hβ _ _).nn) h₁ hu hv'
    (G.within hx) (D.within hz) (G.range hx hz hs) (D.range hz hx hv)

end AH.Sweep.Beacon
