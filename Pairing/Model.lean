module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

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
