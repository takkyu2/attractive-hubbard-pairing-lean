module

public import Pairing.SightSafe
public import Pairing.SightAlert
public import Pairing.LensRare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charge every large two-sided signal to a joint spatial witness -/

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
local notation "M₀" => spacetime δ t U μ β i T
local notation "C₀" => ((β*t)^2*(readingDrift X I β t q + coincide X I β t q))

local notation "P₀" => failed g t U μ β b i m k T
local notation "Q₀" => markers g t U μ β b i m k T
local notation "A₀" => signal δ t β b k d T M₀
local notation "J₀" => clumps g t U μ β b i m k T

theorem paid_signal (hb : 1 ≤ b) (hd : ∀ x y, d x y ≤ length g x y)
    (hl : 1/2 ≤ A₀ (x,y)) :
    ∃ e ∈ J₀, length g x y ≤ span (length g) e ∧
      length g x e.1 ≤ 9*(span (length g) e+1) := by
  unfold clumps
  split
  · rename_i hh
    have hp : Packing (length g) P₀ Q₀ := ((geometry g).pack _).choose_spec
    rcases hh.fault g hb hd hl with h|h
    · obtain ⟨e,he,h₁,h₂⟩ := hp.covers _ h
      exact ⟨e,he,h₁,h₂.trans (by unfold radius; omega)⟩
    obtain ⟨e,he,h₁,_,h₂⟩ := hp.encloses (geometry g) h
    exact ⟨e,he,(length_swap g x y).le.trans h₁,h₂⟩
  exact ⟨(x,y),mem_univ _,le_rfl,by dsimp only; rw [length_zero]; omega⟩

def reading (δ : I → X) (t U μ β b : ℝ) (i : I) (k : ℕ)
    (d : Label m X → Label m X → ℕ) (T : Record X (side n)) :=
  signal δ t β b k d T (spacetime δ t U μ β i T)

theorem signal_cover (hb : 1 ≤ b) (hd : ∀ x y, d x y ≤ length g x y)
    (A : Finset (Label m X)) :
    Veil.Lens.covered (length g) A (reading δ t U μ β b i k d)
      (clumps (n := n) g t U μ β b i m k) :=
  fun _ _ _ h => paid_signal g hb hd h

end AH.Sweep.Beacon
