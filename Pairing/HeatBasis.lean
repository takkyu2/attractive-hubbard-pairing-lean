module

public import Pairing.HeatLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization of linear path tests at the diffusive scale -/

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

local notation "Ω" => Word M I → Word N I → ℝ
local notation "u₁" => (u ∘ e.first)
local notation "u₂" => (u ∘ e.second)

variable {L : ℕ} [NeZero L] (g : Grid δ L) {s : M → ℝ} {v : N → ℝ}

def frontPrice (I : Type) [Fintype I] (T σ : ℝ) :=
  (16384:ℝ)^Fintype.card I * Real.exp (T*(2*(Fintype.card I:ℝ)*(bias σ)^2))

omit [NeZero L] in
theorem linear_diffusive (hu : ∀ b, 0 ≤ u b) (hs : 0 < σ)
    {F : Ω} (hf : ∀ m n, 0 ≤ F m n) :
    linearCost e g u σ (bias σ) F ≤
      frontPrice I (∑ b, u b) σ * weighted g u₁ u₂ (bias σ) F := by
  refine mul_le_mul_of_nonneg_right ?_ (weighted_nn g (fun _ => hu _) (fun _ => hu _) _ hf)
  rw [fix_margin I hs,fix_margin I hs,mul_mul_mul_comm,← mul_pow,← Real.exp_add,
    ← add_mul,frontPrice,show (128:ℝ)*128 = 16384 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ (by positivity))) (by positivity)
  exact le_trans (le_add_of_nonneg_left (add_nonneg
    (sum_nonneg (f := u₁) (fun _ _ => hu _)) (sum_nonneg (f := u₂) fun _ _ => hu _))) e.times.ge

end AH.Census.Group.Heat
