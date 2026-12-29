module

public import Pairing.ShearGauge
public import Pairing.Inflation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Submultiplicative spatial weights on rectangular matrix products -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {X ι κ σ τ : Type} {r : ι → X} {c : κ → X} {u : σ → X}
structure Gauge (X : Type) where
  d : X → X → ℝ
  unit : ∀ x y, 1 ≤ d x y
  refl : ∀ x, d x x = 1
  triangle : ∀ x y z, d x z ≤ d x y * d y z
  q : X → X → ℝ
  save : ℝ
  nn : 0 ≤ save

namespace Gauge
variable (g : Gauge X)

theorem pos (x y : X) : 0 ≤ g.d x y := zero_le_one.trans (g.unit x y)

def lift (r : ι → X) (c : κ → X) (A : Matrix ι κ ℝ) :=
  Matrix.of fun i j => |A i j| * g.d (r i) (c j)

theorem lift_nn (r : ι → X) (c : κ → X) (A : Matrix ι κ ℝ) :
    Controls (g.lift r c A) (g.lift r c A) :=
  Controls.reflect fun _ _ => mul_nonneg (abs_nonneg _) (g.pos ..)

theorem raw (r : ι → X) (c : κ → X) (A : Matrix ι κ ℝ) :
    Controls A (g.lift r c A) := fun _ _ => le_mul_of_one_le_right (abs_nonneg _) (g.unit ..)

def atCut [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (z : X) (r : ι → X) (c : κ → X) (A D : Matrix ι κ ℝ) :=
  shift A D (g.q z ∘ r) (g.q z ∘ c)

variable {g} {A B D : Matrix ι κ ℝ} {F G : Matrix κ σ ℝ}

theorem lift_mul [Fintype κ]
    (h : Controls (g.lift r c A) B) (k : Controls (g.lift c u F) G) :
    Controls (g.lift r u (A*F)) (B*G) := by
  apply Controls.mono (g.lift_nn r u (A * F))
  intro i j
  rw [lift,Matrix.of_apply,Matrix.mul_apply,Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (g.pos ..)).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (g.triangle _ (c l) _) (by positivity :
    0 ≤ |A i l| * |F l j|)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul ((le_abs_self _).trans (h i l)) ((le_abs_self _).trans (k l j))
    ((g.lift_nn c u F).pos l j) (h.pos i l)

def Pays (g : Gauge X) (c : κ → X) (D B : Matrix ι κ ℝ) (z : X) :=
  ∀ i j, |D i j| * g.save ≤ B i j * g.d (c j) z

namespace Pays
variable {z : X} {D' B' : Matrix ι κ ℝ}

theorem pos (h : g.Pays c D B z) (i j) : 0 ≤ B i j :=
  nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg _) g.nn).trans (h i j))
    (zero_lt_one.trans_le (g.unit ..))

theorem mono (h : g.Pays c D B z) (h' : ∀ i j, B i j ≤ B' i j) : g.Pays c D B' z :=
  fun i j => (h i j).trans (mul_le_mul_of_nonneg_right (h' i j) (g.pos ..))

theorem neg (h : g.Pays c D B z) : g.Pays c (-D) B z := by
  intro i j
  rw [Matrix.neg_apply,abs_neg]
  exact h i j

theorem add (h : g.Pays c D B z) (k : g.Pays c D' B' z) :
    g.Pays c (D+D') (B+B') z := by
  intro i j
  simp only [Matrix.add_apply]
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) g.nn).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (h i j) (k i j)

theorem sub (h : g.Pays c D B z) (k : g.Pays c D' B' z) :
    g.Pays c (D-D') (B+B') z := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem before [Fintype κ] (k : g.Pays u F G z) (h : Controls A B) :
    g.Pays u (A*F) (B*G) z := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) g.nn).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,mul_assoc,mul_assoc]
  exact mul_le_mul (h i l) (k l j) (mul_nonneg (abs_nonneg _) g.nn) (h.pos i l)

theorem after [Fintype κ] (h : g.Pays c D B z) (k : Controls (g.lift c u F) G) :
    g.Pays u (D*F) (B*G) z := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) g.nn).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (h i l) (abs_nonneg _)).trans ?_
  rw [mul_right_comm,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.pos ..)
  refine (mul_le_mul_of_nonneg_left (g.triangle _ (u j) _) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (k l j)) (g.pos ..)

end Pays
end Gauge
end AH.Wick.Flux
