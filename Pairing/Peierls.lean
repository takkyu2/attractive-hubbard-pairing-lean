module

public import Pairing.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Electronic twists

The angle of an electron traversing a positive bond is φ/(2L). Both spins
receive the same angle for the pair response. The control experiment with
opposite angles has the same diamagnetic term. The volume is the number of
sites. The derivatives are taken at finite temperature and finite volume.
-/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace

namespace AH

abbrev complexify {ι : Type} (A : Matrix ι ι ℝ) := A.map Complex.ofReal

def field {ι : Type} (A D J : Matrix ι ι ℝ) (a : ℝ) : Matrix ι ι ℂ :=
  complexify A + ((1 - Real.cos a : ℝ) : ℂ) • complexify D +
    ((Real.sin a : ℂ) * Complex.I) • complexify J

def free {ι : Type} [Fintype ι] [DecidableEq ι] (β : ℝ) (K : Matrix ι ι ℂ) :=
  -Real.log (exp ((-β) • K)).trace.re / β

variable {X I : Type} [Fintype X] [AddCommGroup X]
variable (δ : I → X) (t U μ β : ℝ)

def forward (i : I) (s : Bool) : Op X := t • ∑ x, hop s (x + δ i) x
def dia (i : I) : Op X :=
  forward δ t i false + (forward δ t i false)ᵀ +
    (forward δ t i true + (forward δ t i true)ᵀ)
def skew (i : I) (s : Bool) := (forward δ t i s)ᵀ - forward δ t i s
def current (i : I) (opposite : Bool) :=
  if opposite then skew δ t i false - skew δ t i true
  else skew δ t i false + skew δ t i true

variable [Fintype I]

def twisted (i : I) (opposite : Bool) (a : ℝ) : COp X :=
  field (H δ t U μ) (dia δ t i) (current δ t i opposite) a

def fluxFree (i : I) (opposite : Bool) (L : ℕ) (φ : ℝ) :=
  free β (twisted δ t U μ i opposite (φ / (2 * L)))

def response (i : I) (opposite : Bool) (L : ℕ) :=
  (L : ℝ)^2 / Fintype.card X * deriv (deriv (fluxFree δ t U μ β i opposite L)) 0

def stiffness (i : I) (L : ℕ) := response δ t U μ β i false L

end AH
