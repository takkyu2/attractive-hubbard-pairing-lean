module

public import Pairing.Subalgebra
public import Pairing.PairChannel
import Mathlib.Tactic.Linarith

/-! # Resolution of the local vacuum and the sectors with a single defect -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Tensor Copy Split Effective GibbsTrace

variable {Y : Type} [Fintype Y]
def pin (i : Fock Y) : Op Y := diagonal fun a => if a = i then 1 else 0

theorem diag_pin (f : Fock Y → ℝ) (i : Fock Y) :
    diagonal f * pin i = f i • pin i := by
  rw [pin,diagonal_mul_diagonal,← diagonal_smul]
  congr 1; funext j
  by_cases h : j = i <;> simp [h]

theorem pins : (∑ i : Fock Y, pin i) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [pin,Matrix.sum_apply,Matrix.one_apply,h]

theorem pin_sq (i : Fock Y) : (pin i)ᵀ * pin i = pin i := by
  rw [show (pin i)ᵀ = pin i from diagonal_transpose _]
  exact (diag_pin (fun j => if j = i then (1:ℝ) else 0) i).trans (by simp)

theorem vacuum_pin : pin (vac Y) = ground Y * (ground Y)ᵀ := by
  ext i j
  by_cases h : i = vac Y
  · subst i
    simp [pin,ground,Matrix.mul_apply,diagonal_apply,eq_comm]
  simp [pin,ground,Matrix.mul_apply,diagonal_apply,h]

theorem odd_pin (i : Fock Y) (y : Y) :
    mismatch y * pin i = (if i.1 y = i.2 y then (0:ℝ) else 1) • pin i := by
  have he : mismatch y = diagonal (fun z : Fock Y =>
      if z.1 y = z.2 y then (0:ℝ) else 1) := by
    simp only [mismatch,sing,num_diag,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_false,Bool.not_true]
    rw [← Matrix.diagonal_one,diagonal_sub,diagonal_sub,
      diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_add]
    congr 1
    funext z
    cases z.1 y <;> cases z.2 y <;> simp
  rw [he,diag_pin]

theorem dichotomy {i : Fock Y} (h : i ≠ vac Y) :
    (∃ y, mismatch y * pin i = pin i) ∨ (∃ y, pin i * pair y y = pin i) := by
  by_cases e : i.1 = i.2
  · right
    have hn : ∃ y, i.1 y = true := by
      by_contra! hh
      apply h
      apply Move.vacant
      intro y
      exact ⟨by simpa using hh y,by rw [← e]; simpa using hh y⟩
    obtain ⟨y,hy⟩ := hn
    have he : pair y y * pin i = pin i := by
      rw [pair_diag,diag_pin,ite_eq_left (show filled y i from ⟨hy,by rwa [← e]⟩),one_smul]
    refine ⟨y,?_⟩
    have t := congrArg Matrix.transpose he
    rwa [transpose_mul,show (pin i)ᵀ = pin i from diagonal_transpose _,
      show (pair y y)ᵀ = pair y y by rw [pair_diag,diagonal_transpose]] at t
  obtain ⟨y,hy⟩ : ∃ y, i.1 y ≠ i.2 y := by by_contra! he; exact e (funext he)
  exact Or.inl ⟨y,by rw [odd_pin,ite_eq_right hy,one_smul]⟩

variable {X Z : Type} [Fintype X] [Fintype Z] {j : Y → X}
  (m : Move j) (hj : Function.Injective j) {C : Iso X Z}
local notation "L" => Tensor.left (Fock X) (Fock Z)

def Cleared (j : Y → X) (C : Iso X Z) := ∀ y, L (b (j y)) * C = 0

include hj in
theorem clear_pin (h : Cleared j C) {y : Y} {D : Op Y} (he : D * pair y y = D) :
    L (m.inner D) * C = 0 := by
  calc
    _ = L (m.inner (D*pair y y)) * C := by rw [he]
    _ = _ := by
      rw [m.inner_mul hj,m.inner_double,map_mul,Matrix.mul_assoc,pair,map_mul,Matrix.mul_assoc,
        h y,Matrix.mul_zero,Matrix.mul_zero]

end AH.Seed
