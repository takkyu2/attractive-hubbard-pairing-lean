module

public import Pairing.HeatTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A volume and mesh independent cost at the diffusive scale -/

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
local notation "Ω" => Word M I → Word N I → ℝ
local notation "u₁" => (u ∘ e.first)
local notation "u₂" => (u ∘ e.second)
local notation "u₃" => (u ∘ e.early)
local notation "u₄" => (u ∘ e.late)

def bias (σ : ℝ) := 1/(2*σ)

theorem fix_margin (I : Type) [Fintype I] {T : ℝ} (hs : 0 < σ) :
    margin I T σ (bias σ) = (128:ℝ)^Fintype.card I *
      Real.exp (T*(2*(Fintype.card I:ℝ)*(bias σ)^2)) := by
  have he : (8/σ)*(4/bias σ) = 64 := by unfold bias; field_simp; ring
  rw [margin,price,mul_assoc _ ((8/σ)^Fintype.card I),← mul_pow,he,
    mul_right_comm,← mul_pow]
  norm_num

theorem fix_penalty (I : Type) [Fintype I] (v : M → ℝ) (w : N → ℝ) (q : ℝ) :
    penalty I v w q = (2:ℝ)^Fintype.card I * Real.exp
      (((∑ m, v m)+(∑ n, w n))*(4*(Fintype.card I:ℝ)*q^2)) := by
  unfold penalty price
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow ((2:ℝ)^Fintype.card I),← Real.exp_nat_mul,mul_mul_mul_comm,← Real.exp_add]
  push_cast
  congr 1
  · ring
  congr 1
  ring

theorem Windows.times :
    (∑ b, u b) = ((∑ m, u₁ m)+(∑ n, u₂ n))+((∑ a, u₃ a)+(∑ c, u₄ c)) := by
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type]
  rfl

def normalizer (I : Type) [Fintype I] (T σ : ℝ) :=
  (32768:ℝ)^Fintype.card I * Real.exp ((Fintype.card I:ℝ)*T/σ^2)

theorem normalizer_pos (I : Type) [Fintype I] (T σ : ℝ) : 0 < normalizer I T σ :=
  mul_pos (by positivity) (Real.exp_pos _)

theorem diffusive (hu : ∀ b, 0 ≤ u b) (hs : 0 < σ) (F : Ω) :
    allowance e I u σ (bias σ) F ≤
      normalizer I (∑ b, u b) σ * Real.sqrt (squareMean I u₁ u₂ F) := by
  rw [allowance,fix_margin I hs,fix_margin I hs,fix_penalty]
  simp only [Function.comp_apply]
  let l := (∑ m, u (e.first m))+(∑ n, u (e.second n))
  let a := ∑ a, u (e.early a)
  let c := ∑ c, u (e.late c)
  let v := Real.sqrt (squareMean I u₁ u₂ F)
  have he : (∑ b, u b) = l+(a+c) := e.times
  have hp : 0 ≤ a+c := add_nonneg (sum_nonneg fun _ _ => hu _) (sum_nonneg fun _ _ => hu _)
  have h : a*(2*d₀*(bias σ)^2)+c*(2*d₀*(bias σ)^2)+l*(4*d₀*(bias σ)^2) ≤
      d₀*(∑ b, u b)/σ^2 := by
    rw [he,bias]
    field_simp
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) hp]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr h) (show (0:ℝ) ≤ (32768:ℝ)^Fintype.card I by positivity))
    (show 0 ≤ v from Real.sqrt_nonneg _)
  apply le_trans _ hh
  rw [Real.exp_add,Real.exp_add,show (32768:ℝ) = 128*128*2 by norm_num,mul_pow,mul_pow]
  unfold l a c v
  exact le_of_eq (by ring)

end AH.Census.Group.Heat
