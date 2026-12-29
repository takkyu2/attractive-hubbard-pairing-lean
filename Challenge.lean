module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Attractive Hubbard model on a finite torus

All up modes precede all down modes. The sign on the down operators is the
parity of the up configuration. Energies and inverse temperatures are physical.
The parameter U is the magnitude of the on-site attraction.
-/

@[expose] public section
noncomputable section
open Classical Matrix Filter Topology
open scoped Kronecker

namespace AH

abbrev Bits (X : Type) := X → Bool
abbrev Fock (X : Type) := Bits X × Bits X
abbrev Single (X : Type) := Matrix (Bits X) (Bits X) ℝ
abbrev Op (X : Type) := Matrix (Fock X) (Fock X) ℝ
abbrev COp (X : Type) := Matrix (Fock X) (Fock X) ℂ

variable {X I : Type} [Fintype X]

def flip (x : X) (a : Bits X) : Bits X := Function.update a x (!a x)
def sign (b : Bool) : ℝ := if b then -1 else 1
def phase (x : X) (a : Bits X) : ℝ :=
  ∏ y, if Fintype.equivFin X y < Fintype.equivFin X x then sign (a y) else 1

def f (x : X) : Single X :=
  Matrix.of fun a b => if a x = false ∧ flip x a = b then phase x a else 0
def parity (X : Type) [Fintype X] : Single X :=
  diagonal fun a => ∏ x, sign (a x)

/-- The Boolean value false denotes spin up. -/
def c (s : Bool) (x : X) : Op X := if s then parity X ⊗ₖ f x else f x ⊗ₖ 1
def b (x : X) : Op X := c true x * c false x
def num (s : Bool) (x : X) : Op X := (c s x)ᵀ * c s x
def N (X : Type) [Fintype X] : Op X := ∑ x : X, (num false x + num true x)
def double (X : Type) [Fintype X] : Op X := ∑ x : X, num false x * num true x
def hop (s : Bool) (x y : X) : Op X := (c s x)ᵀ * c s y
def pair (x y : X) : Op X := (b x)ᵀ * b y

abbrev Arc (X I : Type) := (X × I) × Bool

variable [AddCommGroup X] [Fintype I]

def src (δ : I → X) (a : Arc X I) := if a.2 then a.1.1 + δ a.1.2 else a.1.1
def dst (δ : I → X) (a : Arc X I) := if a.2 then a.1.1 else a.1.1 + δ a.1.2
def kinetic (δ : I → X) : Op X :=
  ∑ a : Arc X I, (hop false (dst δ a) (src δ a) + hop true (dst δ a) (src δ a))

def H (δ : I → X) (t U μ : ℝ) : Op X :=
  (-t) • kinetic δ - U • double X - μ • N X
def heat (δ : I → X) (t U μ β : ℝ) :=
  NormedSpace.exp ((-β) • H δ t U μ)
def Z (δ : I → X) (t U μ β : ℝ) : ℝ := (heat δ t U μ β).trace
def avg (δ : I → X) (t U μ β : ℝ) (A : Op X) : ℝ :=
  (heat δ t U μ β * A).trace / Z δ t U μ β
def density (δ : I → X) (t U μ β : ℝ) : ℝ := avg δ t U μ β (N X) / Fintype.card X
def G (δ : I → X) (t U μ β : ℝ) (x y : X) : ℝ := avg δ t U μ β (pair x y)
def uniform (δ : I → X) (t U μ β : ℝ) : ℝ :=
  (∑ x, ∑ y, G δ t U μ β x y) / (Fintype.card X : ℝ)^2

abbrev side (n : ℕ) := n + 4
abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Plane (n : ℕ) := Coord n × Coord n
abbrev Cube (n : ℕ) := Fin 3 → Coord n
def square (n : ℕ) (i : Bool) : Plane n := if i then (0,1) else (1,0)
def cubic (n : ℕ) (i : Fin 3) : Cube n := Pi.single i 1
def rad {n : ℕ} (z : Coord n) := min z.val (side n - z.val)
def R {n : ℕ} (x : Plane n) := max (rad x.1) (rad x.2)
def scale (t U : ℝ) := 2*t^2/U
def chem (d : ℕ) (t U ν : ℝ) := -U/2 + (ν-4*d)*scale t U/2

end AH

namespace AH
open NormedSpace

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

def change (B : Op X) (a : ℝ) :=
  (1 - Complex.exp (a * Complex.I)) • complexify B +
    (1 - Complex.exp ((-a : ℂ) * Complex.I)) • complexify Bᵀ

def cell (K ν : ℝ) := ⌈K / Real.sqrt ν⌉₊
def logCell (K ν : ℝ) := Real.log (cell K ν)
def target (K ν : ℝ) := ν * logCell K ν

def power (t U β K ν : ℝ) := 1/(16000000000*(β*scale t U)*target K ν)

end AH

namespace AH

open Classical Matrix Filter Topology NormedSpace

section
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]

/-- A pair twist of φ assigns half this phase to either spin around the torus. -/
def pairFree (δ : I → X) (t U μ β : ℝ) (i : I) (L : ℕ) (φ : ℝ) :=
  free β (twisted δ t U μ i false (φ / (((2 : ℕ) : ℝ) * L)))

def helicity (δ : I → X) (t U μ β : ℝ) (i : I) (L : ℕ) :=
  (L : ℝ)^2 / Fintype.card X * deriv (deriv (pairFree δ t U μ β i L)) 0

end

def CAR : Prop :=
  ∀ (X : Type) [Fintype X] (s r : Bool) (x y : X),
    c s x * c r y + c r y * c s x = 0 ∧
    c s x * (c r y)ᵀ + (c r y)ᵀ * c s x = if s = r ∧ x = y then 1 else 0

/-- The flux is a pair angle. The positive forward hop of either spin
has multiplier exp(i a) with a = φ/(2L). -/
def TwistLaw : Prop :=
  ∀ (X I : Type) [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
    (t U μ β : ℝ) (i : I) (L : ℕ), 0 < β →
    (H δ t U μ).IsSymm ∧ 0 < Z δ t U μ β ∧
    (∀ a, twisted δ t U μ i false a = complexify (H δ t U μ) +
      change (forward δ t i false) a + change (forward δ t i true) a) ∧
    (∀ a, (twisted δ t U μ i false a).IsHermitian ∧
      0 < (exp ((-β) • twisted δ t U μ i false a)).trace.re ∧
      (exp ((-β) • twisted δ t U μ i false a)).trace.im = 0) ∧
    HasDerivAt (pairFree δ t U μ β i L) 0 0 ∧
    DifferentiableAt ℝ (deriv (pairFree δ t U μ β i L)) 0

def threshold (K : ℝ) := 10^24 + 128*(256*(K+1)^2)
def layer (K ν : ℝ) := 128*(cell K ν:ℝ)

def PairBounds (c₃ c₂ α K ν t U β : ℝ) (l : ℕ) : Prop :=
  let d₃ := density (cubic l) t U (chem 3 t U ν) β
  let d₂ := density (square l) t U (chem 2 t U ν) β
  ν/1600000 ≤ d₃ ∧ d₃ ≤ 525000*ν ∧ d₃ < 1/((2:ℕ):ℝ) ∧
  target K ν/1600000 ≤ d₂ ∧ d₂ ≤ 525000*target K ν ∧ d₂ < 1/((2:ℕ):ℝ) ∧
  (∀ x y, c₃ * (Real.sqrt ν)^3 ≤ G (cubic l) t U (chem 3 t U ν) β x y) ∧
  c₃ * (Real.sqrt ν)^3 ≤ uniform (cubic l) t U (chem 3 t U ν) β ∧
  0 < power t U β K ν ∧
  (∀ x y, c₂ * ν * (1+(R (y-x):ℝ))^(-α) ≤ G (square l) t U (chem 2 t U ν) β x y) ∧
  (∀ x y, G (square l) t U (chem 2 t U ν) β x y ≤
    1200000*target K ν*(1+(R (y-x):ℝ))^(-power t U β K ν))

def residue (t U : ℝ) (d l : ℕ) :=
  65536*scale t U*(side l:ℝ)^d*(1/((2:ℕ):ℝ):ℝ)^(side l)

def FluxBounds (K ν t U β : ℝ) (l : ℕ) : Prop :=
  (∀ i, 1/(256*layer K ν*β) - residue t U 3 l ≤
      helicity (cubic l) t U (chem 3 t U ν) β i (side l) ∧
    helicity (cubic l) t U (chem 3 t U ν) β i (side l) ≤ 160000000*scale t U*ν) ∧
  (∀ i, 1/(256*1*β) - residue t U 2 l ≤
      helicity (square l) t U (chem 2 t U ν) β i (side l) ∧
    helicity (square l) t U (chem 2 t U ν) β i (side l) ≤ 110000000*scale t U*target K ν)

/-- For every fixed finite inverse temperature in the window, all axes
have positive bounds independent of the volume. -/
def Superfluid (K ν t U β : ℝ) : Prop :=
  0 < 1/(512*layer K ν*β) ∧ 0 < 1/(512*1*β) ∧
  (∀ᶠ l in atTop,
    (∀ i, 1/(512*layer K ν*β) ≤ helicity (cubic l) t U (chem 3 t U ν) β i (side l)) ∧
    (∀ i, 1/(512*1*β) ≤ helicity (square l) t U (chem 2 t U ν) β i (side l))) ∧
  Tendsto (fun l => (Fintype.card (Plane l):ℝ) *
    uniform (square l) t U (chem 2 t U ν) β) atTop atTop ∧
  Tendsto (fun l => uniform (square l) t U (chem 2 t U ν) β) atTop (𝓝 0)

/-- The same hopping interval works for both dimensions, every temperature
in the window and all sufficiently large side lengths l + 4 of either parity. -/
def LowTemperature : Prop :=
  ∀ K : ℝ, 10^25 ≤ K → ∃ c₃ c₂ α ν₀ : ℝ,
    0 < c₃ ∧ 0 < c₂ ∧ 0 < α ∧ α < 1 ∧ 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → 0 < target K ν ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t U : ℝ, 0 < t → 0 < U → t/U < ε →
        (∀ᶠ l in atTop, ∀ β : ℝ, threshold K ≤ ν*(β*scale t U) →
          PairBounds c₃ c₂ α K ν t U β l ∧ FluxBounds K ν t U β l) ∧
        (∀ β : ℝ, threshold K ≤ ν*(β*scale t U) → Superfluid K ν t U β)

end AH

namespace AH

/- These declarations specify the three tasks on the problem side only.
   Solution has no import of Challenge. Its target proofs use just the
   standard Lean axioms, checked independently of the comparator. -/
private axiom problem₁ : CAR
private axiom problem₂ : TwistLaw
private axiom problem₃ : LowTemperature

theorem fermions : CAR := problem₁
theorem peierls_response : TwistLaw := problem₂
theorem paired_phases : LowTemperature := problem₃

end AH
