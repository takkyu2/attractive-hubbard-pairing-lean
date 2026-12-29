module

public import Pairing.Screened
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A summable majorant on boundary labels -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι κ τ : Type} {A B D : Matrix ι κ ℝ}

theorem Controls.reflect (ha : ∀ i j, 0 ≤ A i j) : Controls A A :=
  fun i j => (abs_of_nonneg (ha i j)).le

theorem Controls.chain (h : Controls A B) (k : Controls B D) : Controls A D :=
  h.mono fun i j => (le_abs_self _).trans (k i j)

theorem Controls.inflate (h : Controls A B) {a : ℝ} (ha : 0 ≤ a) :
    Controls (a • A) (a • B) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (h i j) ha

theorem Controls.lift (h : Controls A B) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    Controls (a • A) (b • B) :=
  (h.inflate ha).mono fun i j => mul_le_mul_of_nonneg_right hab (h.pos i j)

end AH.Wick

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {C H a : ℝ}
  {W : SqR Ω} {L : Matrix κ Ω ℝ} {R : Matrix Ω κ ℝ} {Q : SqR κ}

structure Profile (W : SqR Ω) (C : ℝ) : Prop where
  cost : 1 ≤ C
  diag : ∀ x, W x x = 1
  symm : ∀ x y, W x y = W y x
  nn : Controls W W
  convolution : Controls (W*W) (C • W)

structure Access (W : SqR Ω) (L : Matrix κ Ω ℝ) (R : Matrix Ω κ ℝ)
    (Q : SqR κ) (H : ℝ) : Prop where
  cost : 0 ≤ H
  left : Controls L L
  right : Controls R R
  major : Controls Q Q
  cross : Controls (R*Q*L) (H • W)

theorem Profile.compose (g : Profile W C)
    {X Y : SqR Ω} (hx : Controls X (a • W)) (hy : Controls Y (H • W))
    (ha : 0 ≤ a) (hh : 0 ≤ H) :
    Controls (X*Y) ((a*H*C) • W) := by
  apply (hx.mul hy).chain
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_smul (a*H)]
  exact g.convolution.inflate (mul_nonneg ha hh)

theorem Profile.right (g : Profile W C)
    {X : SqR Ω} (hx : Controls X (a • W)) (ha : 0 ≤ a) :
    Controls (X*W) ((a*C) • W) := by
  simpa using g.compose hx (show Controls W ((1:ℝ) • W) by simpa using g.nn) ha zero_le_one

theorem Profile.left (g : Profile W C)
    {X : SqR Ω} (hx : Controls X (a • W)) (ha : 0 ≤ a) :
    Controls (W*X) ((a*C) • W) := by
  simpa using g.compose (show Controls W ((1:ℝ) • W) by simpa using g.nn) hx zero_le_one ha

theorem Profile.tr (g : Profile W C)
    {X : SqR Ω} (hx : Controls X (a • W)) : X.trace ≤ a * Fintype.card Ω := by
  refine (le_abs_self _).trans (hx.tr.trans_eq ?_)
  rw [Matrix.trace_smul,Matrix.trace]
  simp [g.diag]

end AH.Wick.Patch
