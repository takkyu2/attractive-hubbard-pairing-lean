module

public import Pairing.HeatMargin
public import Pairing.HeatSeed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The square norm of a test on both sides of the seed -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I A B C M N : Type} [AddCommGroup X] {δ : I → X}
  {l : ℕ} {D : B → Bin l} {τ : ℝ} [Fintype I] [Fintype B]
  [Fintype M] [Fintype N] [Fintype A] [Fintype C]
  (e : Windows M N A C B) {u : B → ℝ} {q σ : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
local notation "w₀" => (0 : I → ℝ)
local notation "Ω" => Word M I → Word N I → ℝ

theorem weighted_pair {P Q : Type} [Fintype P] [Fintype Q]
    (f : P → Q → ℝ) (w : P → Q → ℝ) (a : P → ℝ) (b : Q → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) {V W : ℝ} (hv : 0 ≤ V) (hW : 0 ≤ W)
    (hf : ∑ i, ∑ j, (f i j)^2 * w i j ≤ V^2)
    (hg : ∑ i, ∑ j, w i j * (a i * b j)^2 ≤ W^2) :
    ∑ i, ∑ j, f i j * w i j * (a i * b j) ≤ V*W := by
  let s (i j) := Real.sqrt (w i j)
  have he (i j) : s i j ^ 2 = w i j := Real.sq_sqrt (hw i j)
  have e (i j) : f i j * s i j * (s i j * (a i * b j)) = f i j * w i j * (a i*b j) := by
    rw [← he]; ring
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun ij : P × Q => f ij.1 ij.2 * s ij.1 ij.2)
    (fun ij => s ij.1 ij.2 * (a ij.1 * b ij.2))
  simp only [Fintype.sum_prod_type,e,mul_pow (f _ _),mul_pow (s _ _),he] at h
  apply le_of_sq_le_sq _ (mul_nonneg hv hW)
  rw [mul_pow]
  exact h.trans (mul_le_mul hf hg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (sq_nonneg _)) (sq_nonneg _))

variable {L : ℕ} [NeZero L] (g : Grid δ L)
def excursion (q : ℝ) (s : Word B I) := Real.exp (q * mileage g (dest δ s))

theorem excursion_sq (hq : 0 ≤ q) (hq' : 2*q ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) :
    ∑ s, run u w₀ s * (excursion g q s)^2 ≤ price I (∑ b, u b) (2*q) := by
  simpa only [excursion,← Real.exp_nat_mul,Nat.cast_ofNat,mul_assoc] using
    moment g (show 0 ≤ 2*q by positivity) hq' hu hl

def squareMean (I : Type) [Fintype I] (l : M → ℝ) (r : N → ℝ)
    (F : Word M I → Word N I → ℝ) :=
  ∑ m, ∑ n, (F m n)^2 * (run l (0 : I → ℝ) m * run r 0 n)

theorem squareMean_nn {l : M → ℝ} {r : N → ℝ} (hl : ∀ m, 0 ≤ l m)
    (hr : ∀ n, 0 ≤ r n) (F : Ω) : 0 ≤ squareMean I l r F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
    (mul_nonneg (run_nn hl _ _) (run_nn hr _ _))

end AH.Census.Group.Heat
