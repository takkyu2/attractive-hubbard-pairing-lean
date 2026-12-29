module

public import Pairing.Acceleration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A path with nonzero net displacement makes the second-order trace positive -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.Second
open GibbsTrace Records

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pathJet (A d : SqR ι) :=
  coeff A (Matrix.of fun i j => A i j * d i j)
    (Matrix.of fun i j => A i j * d i j ^ 2)

def moment (T : Quad ι) (i j : ι) (r : ℝ) :=
  T.toBlocks₁₂.toBlocks₁₂ i j + 2*r*T.toBlocks₁₁.toBlocks₁₂ i j +
    r^2*T.toBlocks₁₁.toBlocks₁₁ i j

omit [Fintype ι] [DecidableEq ι] in
theorem moment_eq (A B C : SqR ι) (i j : ι) (r : ℝ) :
    moment (coeff A B C) i j r = C i j + 2*r*B i j + r^2*A i j := rfl

omit [Fintype ι] in
theorem moment_zero (i j : ι) (r : ℝ) :
    moment (1 : Quad ι) i j r = r^2 * (if i = j then 1 else 0) := by
  rw [← Second.one,constant,moment_eq,Matrix.zero_apply,Matrix.one_apply]
  ring

theorem power (A d : SqR ι) (n : ℕ) :
    ∃ B C, pathJet A d ^ n = coeff (A^n) B C := by
  induction n with
  | zero => exact ⟨0,0,by rw [pow_zero,pow_zero]; exact one.symm⟩
  | succ n ih =>
    obtain ⟨B,C,he⟩ := ih
    rw [pow_succ',pow_succ',he,pathJet,mul]
    exact ⟨_,_,rfl⟩

theorem recurrence (A d : SqR ι) (n : ℕ) (i j : ι) (r : ℝ) :
    moment (pathJet A d ^ (n+1)) i j r =
      ∑ l, A i l * moment (pathJet A d ^ n) l j (r+d i l) := by
  obtain ⟨B,C,he⟩ := power A d n
  rw [pow_succ',he,pathJet,mul,moment_eq]
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,smul_eq_mul,Matrix.of_apply,
    Finset.mul_sum,← sum_add_distrib,moment_eq]
  refine sum_congr rfl fun l _ => ?_
  ring

variable {A : SqR ι} (d : SqR ι) (ha : ∀ i j, 0 ≤ A i j)
include ha

theorem positive (n : ℕ) (i j : ι) (r : ℝ) :
    0 ≤ moment (pathJet A d ^ n) i j r := by
  induction n generalizing i r with
  | zero => rw [pow_zero,moment_zero]; split <;> positivity
  | succ n ih =>
    rw [recurrence]
    exact sum_nonneg fun l _ => mul_nonneg (ha _ _) (ih ..)

theorem follow (a : ℕ → ι) (v w : ℝ)
    (h₁ : ∀ m, A (a (m+1)) (a m) = w)
    (h₂ : ∀ m, d (a (m+1)) (a m) = v)
    (n : ℕ) (r : ℝ) :
    w^n * (r+n*v)^2 ≤ moment (pathJet A d ^ n) (a n) (a 0) r := by
  induction n generalizing r with
  | zero => simp [moment_zero]
  | succ n ih =>
    rw [recurrence]
    refine le_trans ?_ (single_le_sum (f := fun l => A (a (n+1)) l *
        moment (pathJet A d ^ n) l (a 0) (r+d (a (n+1)) l))
      (fun l _ => mul_nonneg (ha _ _) (positive d ha ..)) (mem_univ (a n)))
    rw [h₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (r+v)) (ha _ _))
    rw [h₁]
    exact le_of_eq (by push_cast; ring)

omit ha in
theorem weighted_trace (p : ι → ℝ) (n : ℕ) :
    acceleration (constant (diagonal p) * (pathJet A d)^n) =
    ∑ j, p j * moment ((pathJet A d)^n) j j 0 := by
  obtain ⟨B,C,he⟩ := power A d n
  rw [he,mul_left,acceleration_coeff]
  simp [trace,diagonal_mul,moment_eq]

theorem positive_trace (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) :
    0 ≤ acceleration (constant (diagonal p) * (pathJet A d)^n) := by
  rw [weighted_trace]
  exact sum_nonneg fun _ _ => mul_nonneg (hp _) (positive d ha ..)

theorem loop (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (a : ℕ → ι) (v w : ℝ)
    (h₁ : ∀ m, A (a (m+1)) (a m) = w)
    (h₂ : ∀ m, d (a (m+1)) (a m) = v)
    (L : ℕ) (hc : a L = a 0) (h₀ : p (a 0) = 1) :
    w^L * (L*v)^2 ≤ acceleration (constant (diagonal p) * (pathJet A d)^L) := by
  rw [weighted_trace]
  refine le_trans ?_ (single_le_sum (f := fun j => p j * moment ((pathJet A d)^L) j j 0)
    (fun j _ => mul_nonneg (hp _) (positive d ha ..)) (mem_univ (a 0)))
  simpa only [h₀,one_mul,hc,zero_add] using! follow d ha a v w h₁ h₂ L 0

end AH.Second
