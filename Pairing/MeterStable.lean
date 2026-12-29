module

public import Pairing.MeterDrift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous near and distant estimates for the eight-way scalar test -/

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
local notation "π₁" => (labelAt (n := n) (X := X) (I := I) m k)

variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
  {u v : ι → Point X I (side n)} {u' v' : τ → Point X I (side n)}
  {χ : Point X I (side n) → ℝ} {S : Finset (Label m X)}
  {f h : Index X I → X}
local notation "W₀" => envelope d b
local notation "th" => (h = head δ ∨ h = tail δ)

variable (G : Gallery δ t β b Y k d T A A' u v u' v' χ S)
include G

theorem Gallery.near_level (ht : sameClock T T') (r : Bond m X) :
    |levelAt δ t β b Y k d T A r - levelAt δ t β b Y k d T' A' r| ≤ 1/4 := by
  apply level_drift G.grid G.pos.1 G.pos.2.1
  intro x y _ f h hf hh
  rw [one_mul]
  exact (G.diff hf hh ht x y).trans ((le_abs_self _).trans
    ((G.read hf hh).1 x y))

theorem Gallery.far_level (ht : sameClock T T') (x y : Label m X) {s : ℕ}
    (hw : ∀ y, ∑ z, W₀ z y ≤ 768)
    (hi : ∀ i, s + 3*d x y < d x (π₁ (v i)))
    (hj : ∀ j, s + 3*d x y < d x (π₁ (u j)))
    (hs : ∀ z ∈ S, s + 3*d x y < d x z) :
    |levelAt δ t β b Y k d T A (x,y) - levelAt δ t β b Y k d T' A' (x,y)| ≤ 1/b^s/4 := by
  apply level_drift G.grid G.pos.1 G.pos.2.1
  intro p q hp f h hf hh
  have h₀ (z) (hz : s + 3*d x y < d x z) :
      s + 2*d p q < d p z ∧ s + 2*d p q < d q z := by
    have h₁ := G.grid.tri x y z
    have h₂ := G.grid.swap y x
    rcases hp with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    omega
  apply (G.diff hf hh ht p q).trans
  refine (le_abs_self _).trans (G.remote hf hh ?_ ?_ (fun z hz => (h₀ z (hs _ hz)).1.le) (hw q))
  · intro i he
    have ht' := (h₀ _ (hi i)).1
    rw [he,G.grid.self] at ht'
    omega
  intro j he
  have ht' := (h₀ _ (hj j)).2
  rw [he,G.grid.self] at ht'
  omega

end AH.Sweep.Beacon
