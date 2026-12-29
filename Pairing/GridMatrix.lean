module

public import Pairing.AntiPeriod
public import Pairing.Scatter
import Mathlib.Tactic.Abel

/-! # An exactly local determinant for every one-colour record -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Wick.Clock
open GibbsTrace

variable {n : ℕ} {X : Type} [Fintype X]

abbrev Grid (n : ℕ) (X : Type) := Fin (n+1) × X
def free (n : ℕ) (X : Type) := diff n ⊗ₖ (1 : SqR X)
def prop (n : ℕ) (X : Type) := primitive n ⊗ₖ (1 : SqR X)

theorem inverse (n : ℕ) (X : Type) [Fintype X] : free n X * prop n X = 1 := by
  rw [free,prop,← mul_kronecker_mul,fundamental,one_mul,one_kronecker_one]

theorem normalization (n : ℕ) (X : Type) [Fintype X] : (free n X).det = dimension X := by
  rw [free,det_kronecker,diff_det,det_one,one_pow,mul_one]
  simp [dimension,Bits]

variable (x y : Fin (n+1) → X) (a b : Fin (n+1) → ℝ)

def atSite (i : Fin (n+1)) : Grid n X := (i,x i)

omit [Fintype X] in
theorem atSite_inj : Function.Injective (atSite x) :=
  fun _ _ h => congrArg Prod.fst h

def pick := gather (atSite x)

theorem pick_prop :
    pick x * prop n X * (pick y)ᵀ = bareMatrix x y := by
  rw [pick,pick,compression]
  ext i j
  simp only [Matrix.submatrix_apply,prop,kroneckerMap_apply,atSite,primitive,Matrix.of_apply,
    Matrix.one_apply,bareMatrix]
  split <;> simp

def changeRows := (diagonal a - 1) * pick y * free n X + diagonal b * pick x

def system := free n X + (pick y)ᵀ * changeRows x y a b

theorem condensed :
    1 + changeRows x y a b * prop n X * (pick y)ᵀ = pencil (bareMatrix x y) a b := by
  have he : pick y * (pick y)ᵀ = 1 := projector (atSite_inj y)
  rw [changeRows,Matrix.add_mul,Matrix.mul_assoc _ (free n X),inverse,Matrix.mul_one,
    Matrix.add_mul,Matrix.mul_assoc _ (pick y),he,Matrix.mul_one,
    Matrix.mul_assoc (diagonal b),Matrix.mul_assoc (diagonal b),pick_prop,
    ← add_assoc,show 1 + (diagonal a - 1) = diagonal a by abel]
  ext i j
  simp only [pencil,Matrix.of_apply,Matrix.add_apply,Matrix.diagonal_apply,Matrix.diagonal_mul,
    Matrix.one_apply]
  split <;> simp

theorem grid_det : (system x y a b).det =
    dimension X * (pencil (bareMatrix x y) a b).det := by
  rw [system,scattering_det _ _ _ _ (inverse n X),normalization,condensed]

theorem trace_eq_det :
    (ordered (fun i => gate (x i) (y i) (a i) (b i))).trace =
    (system x y a b).det := by
  rw [grid_det]
  exact gate_det x y a b

theorem grid_green (h : (system x y a b).det ≠ 0) :
    ((system x y a b)⁻¹).submatrix (atSite x) (atSite y) =
      green (bareMatrix x y) a b := by
  have hp : (pencil (bareMatrix x y) a b).det ≠ 0 :=
    fun hz => h (by rw [grid_det,hz,mul_zero])
  have hu := transmission _ _ (pick y)ᵀ (changeRows x y a b) (inverse n X)
    (by rw [condensed]; exact hp)
  rw [condensed,← system] at hu
  rw [← compression]
  change pick x * _ * (pick y)ᵀ = _
  rw [Matrix.mul_assoc,hu,← Matrix.mul_assoc,← Matrix.mul_assoc,pick_prop]
  rfl

end AH.Wick.Clock
