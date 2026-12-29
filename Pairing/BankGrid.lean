module

public import Pairing.BankPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Buffer depth in a pseudometric on the labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wick Wick.Patch GibbsTrace Wire Spectral Records Panel

variable {Y b x z : ℝ} {l m n s : ℕ}

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

variable [DecidableEq ι] [DecidableEq τ] [DecidableEq σ]

variable {d : Ω → Ω → ℕ} {i j u v : σ}
local notation "P₁" => envelope d b

def Buffered (M : SqR σ) (r c : ι → σ) (χ : σ → ℝ)
    (f : σ → Ω) (d : Ω → Ω → ℕ) :=
  ∀ u i, rim M r c u i ≠ 0 →
    d (f u) (f i) ≤ 1 ∧ ∀ z, χ z = 0 → 4096 ≤ d (f u) (f z)

def Abrupt (M M' : SqR σ) (χ : σ → ℝ) (f : σ → Ω) (d : Ω → Ω → ℕ) :=
  ∀ i j, wall M M' χ i j ≠ 0 →
    d (f i) (f j) ≤ 1 ∧ (χ i = 0 ∨ χ j = 0)

def Rapid (A : SqR σ) (f : σ → Ω) (d : Ω → Ω → ℕ) (b Y : ℝ) :=
  ∀ i j, |A i j| * (b^10)^d (f i) (f j) ≤ 2*Y^163

omit [Fintype σ] [Fintype Ω] [DecidableEq σ] in
theorem Rapid.controls {A : SqR σ} (h : Rapid A f d b Y) (hb : 256 ≤ b) (hy : 1024 ≤ Y) :
    Controls A ((2*Y^163) • (Matrix.submatrix P₁ f f)) := by
  intro i j
  have hp : 0 < b := by linarith
  have hu : 0 < Y := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (rate_lower hb (d (f i) (f j)))
    (by positivity : 0 ≤ 2*Y^163))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh := h i j
  rw [← pow_mul] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ b)
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10))) (abs_nonneg _)) hh

omit [Fintype σ] [Fintype Ω] [DecidableEq ι] [DecidableEq τ] in
theorem buffer_ends (g : Geometry d) (h : Buffered M r c χ f d)
    (h' : Buffered M'ᵀ c' r' χ f d) (he : ByRim M M' r c r' c' u v i j) :
    d (f u) (f i) ≤ 1 ∧ d (f v) (f j) ≤ 1 ∧ ∀ z, χ z = 0 → 4096 ≤ d (f u) (f z) ∨ 4096 ≤ d (f v) (f z) := by
  refine ⟨?_,?_,?_⟩
  · rcases he.1 with rfl|hi
    · simp [g.self]
    exact (h _ _ hi).1
  · rcases he.2.1 with rfl|hj
    · simp [g.self]
    exact (h' _ _ hj).1
  intro z hz
  exact he.2.2.imp (fun hi => (h _ _ hi).2 z hz) (fun hj => (h' _ _ hj).2 z hz)

end AH.Sweep.Beacon
