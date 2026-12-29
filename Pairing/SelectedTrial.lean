module

public import Pairing.SeedCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Selecting a normalized pure state with the taper constraint -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Seed
open Split Copy Effective Kraus

variable {X : Type} [Fintype X] {C : Iso X X} {p q : X → ℝ}
  {u : Ket X} (d : Divider id p q C) (hu : Paired u)

theorem mass_strict {B : Op X} {r : ℝ} (h : bracket u B < r * mass u) : 0 < mass u := by
  by_contra! hz
  have he := le_antisymm hz (mass_nonneg u)
  rw [mass_sum] at he
  have ht : u = 0 := by
    ext i j
    cases j
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k ()))).mp
      he i (mem_univ i))
  simp [ht,bracket,mass] at h

theorem scaled (B : Op X) (t : ℝ) (u : Ket X) :
    bracket (t • u) B = t^2 * bracket u B := by
  simp only [bracket,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,
    smul_eq_mul,sq]

theorem decompose (C : Iso X X) (u : Ket X) (B : Op X) :
    bracket u (front C B) = ∑ k, bracket (part C k*u) B := by
  change bracket u (Cᵀ * Tensor.left (Fock X) (Fock X) B * C) = _
  rw [left_sum,bracket_sum]
  simp only [bracket,transpose_mul,Matrix.mul_assoc]

include d hu
theorem select {B : Op X} {r : ℝ} (h : bracket u (front C B) < r * mass u) :
    ∃ v : Ket X, Paired v ∧ mass v = 1 ∧ (∀ x, q x = 0 → b x * v = 0) ∧
      bracket v B ≤ r := by
  let w (k) := part C k * u
  have hs : ∑ k, mass (w k) = mass u := by
    have he := decompose C u 1
    rwa [front_unit d.toPassive,bracket_one,eq_comm,show
      (∑ k, bracket (part C k * u) 1) = ∑ k, mass (w k) by simp only [bracket_one,w]] at he
  obtain ⟨k,hk⟩ : ∃ k, bracket (w k) B < r * mass (w k) := by
    by_contra! hh
    have he := sum_le_sum (s := univ) fun k _ => hh k
    rw [← Finset.mul_sum,hs] at he
    exact (not_lt.mpr he) ((decompose C u B) ▸ h)
  let t := (Real.sqrt (mass (w k)))⁻¹
  have hp := mass_strict hk
  have ht : t^2 * mass (w k) = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨t • w k,?_,(mass_smul _ _).trans ht,?_,?_⟩
  · intro x
    unfold w
    rw [Matrix.mul_smul,← Matrix.mul_assoc,(d.toPassive.preserves k x).eq,
      Matrix.mul_assoc,hu x,Matrix.mul_zero,smul_zero]
  · intro x hx
    have he := congrArg (fun T => part T k) (d.outer x)
    rw [part_left,hx,zero_smul,show part (0 : Iso X X) k = 0 by ext; rfl] at he
    unfold w
    rw [Matrix.mul_smul,← Matrix.mul_assoc,he,Matrix.zero_mul,smul_zero]
  rw [scaled]
  apply (mul_le_mul_of_nonneg_left hk.le (sq_nonneg t)).trans_eq
  rw [mul_left_comm,ht,mul_one]

end AH.Seed
