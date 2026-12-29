module

public import Pairing.TieReference
public import Pairing.BlockSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reference density and the relative price of an edge -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray


variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

structure Dial (E : Type) where
  n : E → ℕ
  h : ℕ
  m : ℕ
  R : ℕ
  δ : ℝ
  ζ : ℝ
  b : ℝ
  gap : Window m R δ
  sep : h ≤ m
  hz : 0 < ζ
  cap : ∀ e, (n e:ℝ) ≤ Real.exp b * R

namespace Dial
variable (G : Dial E)

def baseline (_ : E) := prior G.ζ
def defect (e : E) := rest (G.n e) G.h G.m G.R G.δ G.ζ
def unitCost := cost G.m G.δ G.ζ G.b
def central (e : E) (j : ℤ) := j ∈ centers (G.n e) (G.m+G.h) G.R
def trueRange (e : E) (j : ℤ) (x : Off) :=
  j-x.1 ∈ centers (G.n e) G.m G.R ∧ |x.1| ≤ (G.m:ℤ)
def free (e : E) (j : ℤ) (x : Off) :=
  if G.trueRange e j x then packet (G.n e) G.h G.δ G.ζ (j-x.1) x.2 else 0
def charge (e : E) (j : ℤ) (x : Off) :=
  G.free e j x / (G.defect e j * G.baseline e x)

omit [Fintype E] in
theorem pos (e : E) (x : Off) : 0 < G.baseline e x := prior_pos G.hz x

omit [Fintype E] in
theorem law : Law G.baseline := ⟨fun e x => (G.pos e x).le,fun _ => prior_total G.hz⟩

omit [Fintype E] in
theorem defect_nn (e : E) (j : ℤ) : 0 ≤ G.defect e j := G.gap.rest_nn G.sep _ _

theorem defect_pos (ht : t ∈ base G.n) (e : E) : 0 < G.defect e (t e) :=
  G.gap.rest_pos G.sep ((coeff_pos ..).mpr ((within G.n t).mp ht e))

omit [Fintype E] in
theorem free_nn (e : E) (j : ℤ) (x : Off) : 0 ≤ G.free e j x :=
  ite_nonneg (packet_pos ..).le le_rfl

omit [Fintype E] in
theorem charge_nn (e : E) (j : ℤ) (x : Off) : 0 ≤ G.charge e j x :=
  div_nonneg (G.free_nn ..) (mul_nonneg (G.defect_nn ..) (G.pos ..).le)

theorem settle (ht : t ∈ base G.n) (e : E) (x : Off) :
    G.defect e (t e) * G.baseline e x * G.charge e (t e) x = G.free e (t e) x :=
  mul_div_cancel₀ _ (mul_pos (G.defect_pos ht e) (G.pos ..)).ne'

theorem bound (ht : t ∈ base G.n) (e : E) (x : Off) :
    G.charge e (t e) x ≤ Real.exp (G.unitCost - G.ζ/4*(x.2:ℝ)^2) := by
  rw [charge,div_le_iff₀ (mul_pos (G.defect_pos ht e) (G.pos ..)),
    mul_comm (Real.exp _),mul_assoc,free]
  split
  · rename_i h
    exact G.gap.dominate G.sep (G.cap e) G.hz x h.1 h.2
  exact mul_nonneg (G.defect_nn ..) (mul_nonneg (G.pos ..).le (Real.exp_pos _).le)

end Dial
end AH.Tie
