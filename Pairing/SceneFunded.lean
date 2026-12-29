module

public import Pairing.SceneFare

/-! # Supply at every accepted closed output, using its own two failure sets -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane.Scene
open Label Records Sweep Sweep.Panel Wick Wick.Clock

variable {X I C E : Type} [Fintype X] [Fintype I] [AddCommGroup X] [Fintype E] {n : ℕ}

def Supplied (s : Scene C X I n) (δ : I → X) (t U μ β : ℝ) (i : I)
    (b c H : ℝ) (Z V : Record X (side n) → Finset C) : Prop :=
  ∀ (r : s.L.Perm) (f : s.L.Paths), s.accepted r (shut _) f →
    (spacetime δ t U μ β i (s.full r (shut _) f)).det ≠ 0 →
    ∀ o, o ∉ Z (s.full r (shut _) f) → o ∉ V (s.full r (shut _) f) →
      H ≤ s.tests.leftover b c r f o

variable [Fintype C]

structure Funded (s : Scene C X I n) (δ : I → X) (t U μ β : ℝ) (i : I)
    (p : Bool → X) (τ : Stamp (side n) (width X I)) (T : Record X (side n))
    (u v : E → C) (p₁ : Bool → C) (ρ : C → C → ℕ)
    (k N D a : ℕ) (w Y ε b y c q H : ℝ)
    (Z V : Record X (side n) → Finset C) : Prop where
  screened : s.Screened δ t U μ β i p τ T ρ a w Y ε (V T)
  ready : s.L.Ready u v p₁ ρ 3 k N D b y c q
  supplied : s.Supplied δ t U μ β i b c H Z V

end AH.Fibre.Lane.Scene
