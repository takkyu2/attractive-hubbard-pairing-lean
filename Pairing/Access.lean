module

public import Pairing.Inflation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A criterion that stays small for arbitrarily many simultaneous edits -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {C H a : ℝ}
  {W : SqR Ω} {L : Matrix κ Ω ℝ} {R : Matrix Ω κ ℝ} {Q : SqR κ}

def coat (L : Matrix κ Ω ℝ) (W : SqR Ω) (R : Matrix Ω κ ℝ) (a : ℝ) :=
  a • (L*W*R)

variable (g : Profile W C) (h : Access W L R Q H)
include g h

local notation "B₀" => (coat L W R a * Q)

theorem Access.square (ha : 0 ≤ a) :
    Controls (B₀ * B₀) ((a*H*C^2) • B₀) := by
  have hh := h.cost
  have hc := zero_le_one.trans g.cost
  have hv := g.right (g.left h.cross hh) (mul_nonneg hh hc)
  have ht := (((h.left.mul hv).mul h.right).mul h.major).inflate
    (mul_nonneg ha ha)
  simp only [coat,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_smul] at ht ⊢
  rwa [show a*H*C^2*a = a*a*(H*C*C) by ring]

theorem Access.closed (ha : 0 ≤ a) :
    (B₀).trace ≤ a*(H*C) * Fintype.card Ω := by
  have ht := (g.right h.cross h.cost).inflate ha
  rw [smul_smul] at ht
  rw [coat,Matrix.smul_mul,Matrix.mul_assoc,trace_smul,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  simpa only [trace_smul,Matrix.mul_assoc] using g.tr ht

theorem Access.opened (ha : 0 ≤ a) :
    Controls (R*(Q*B₀)*L) ((a*H^2*C^2) • W) := by
  have hh := h.cost
  have hc := zero_le_one.trans g.cost
  have hv := (g.compose (g.right h.cross hh) h.cross (mul_nonneg hh hc) hh).inflate ha
  simp only [coat,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_smul] at hv ⊢
  rw [show a*H^2*C^2 = a*(H*C*H*C) by ring]
  exact hv

variable [DecidableEq κ]

theorem Access.contract (ha : 0 ≤ a) (ht : 2 * (a*H*C^2) ≤ 1) :
    Resolves B₀ (1 + (2:ℝ) • B₀) ∧
    Controls ((1 + (2:ℝ) • B₀) * B₀) ((2:ℝ) • B₀) := by
  have hp : Controls B₀ B₀ :=
    (((h.left.mul g.nn).mul h.right).inflate ha).mul h.major
  have hs (i j) : 2 * (B₀ * B₀) i j ≤ B₀ i j := by
    apply (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (h.square g ha i j)) (show (0:ℝ) ≤ 2 by norm_num)).trans
    rw [Matrix.smul_apply,smul_eq_mul,← mul_assoc]
    exact mul_le_of_le_one_left (hp.pos i j) ht
  refine ⟨Resolves.small hp.pos hs,?_⟩
  have hw : Controls ((1 : SqR κ) + (2:ℝ) • B₀) (1 + (2:ℝ) • B₀) :=
    Controls.one.add (hp.inflate (by norm_num))
  apply (hw.mul hp).mono
  intro i j
  rw [Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.smul_apply,smul_eq_mul]
  linarith only [hs i j]

end AH.Wick.Patch
