module

public import Pairing.ScoreGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # One side threshold for the two winding errors at arbitrary inverse temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Records GibbsTrace Panel Census.Group Filter Topology Spectral

open Wick
variable {m n l d r N A w : ℕ} {t U β H b ε : ℝ}

structure Control (l r N A : ℕ) (t U H ε : ℝ) : Prop where
  clock : SmallGaps l A t U ε
  error : ∀ (X : Type) [Fintype X] (β : ℝ) (m d w : ℕ),
      0 < β → β*scale t U/(side m:ℝ) ≤ (dilate t U) → d ≤ 3 → (Fintype.card X:ℝ) ≤ cubic l →
      w ≤ A * Fintype.card X →
      recordedPrice X l m 300 t β (dilate t U) (clockWidth l)
        (panelPrice d (Fintype.card X*r + Fintype.card X*N) (Fintype.card X) H (dilate t U)) w /
          ((side l:ℝ)*saving l) ≤ ε/(side l:ℝ)

theorem control (ht : 0 < t) (hU : 0 < U) (hH : 0 ≤ H) (he : 0 < ε) (r N A : ℕ) :
    ∀ᶠ l in atTop, Control l r N A t U H ε := by
  filter_upwards [gaps_small ht hU he A,score_small ht hU hH he r N A] with l hg hs
  exact ⟨hg,hs⟩

end AH.Sweep.Beacon
