module

public import Pairing.PricingApply
public import Pairing.ScopePass

/-! # Local comparison and readout for one closed electronic anchor -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane.Scene
open Function Label Roll GibbsTrace Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C : Type} [Fintype X] [Fintype I] [AddCommGroup X] {n : ℕ}

structure Screened (s : Scene C X I n) (δ : I → X) (t U μ β : ℝ) (i : I)
    (p : Bool → X) (τ : Stamp (side n) (width X I)) (T : Record X (side n))
    (ρ : C → C → ℕ) (D : ℕ) (b Y ε : ℝ) (fail : Finset C) : Prop where
  verified : s.Verified δ t U μ β i
  central : s.central p τ
  prices : Prices s.L s.ends (s.matrix δ t U μ β i) ρ D b Y ε
  initial : s.accepted s.start (shut _) s.initial
  origin : s.anchor = T
  stock : ∀ a c, ∀ o ∉ fail,
    s.tests.leftover a c s.start s.initial o = s.L.reserve a c s.start o

end AH.Fibre.Lane.Scene
