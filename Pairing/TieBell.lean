module

public import Pairing.TieTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian packets and the local comparison with a binomial -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

def core (h : ℕ) : Finset ℤ := Icc (-(h:ℤ)) h

@[simp] theorem core_iff : u ∈ core h ↔ |u| ≤ (h:ℤ) := by
  rw [core,mem_Icc,abs_le]

def normal (h : ℕ) (ζ : ℝ) := ∑ u ∈ core h, Real.exp (-ζ*(u:ℝ)^2)
def bell (h : ℕ) (ζ : ℝ) (u : ℤ) := Real.exp (-ζ*(u:ℝ)^2) / normal h ζ

theorem normal_one (h : ℕ) (ζ : ℝ) : 1 ≤ normal h ζ := by
  have h₀ : Real.exp (-ζ*((0:ℤ):ℝ)^2) ≤ normal h ζ := (single_le_sum (s := core h) (f := fun u : ℤ => Real.exp (-ζ*(u:ℝ)^2))
    (fun _ _ => (Real.exp_pos _).le) (a := 0) (by simp))
  rw [Int.cast_zero,sq,zero_mul,mul_zero,Real.exp_zero] at h₀
  exact h₀

theorem normal_pos (h : ℕ) (ζ : ℝ) : 0 < normal h ζ :=
  zero_lt_one.trans_le (normal_one h ζ)

theorem bell_pos (h : ℕ) (ζ : ℝ) (u : ℤ) : 0 < bell h ζ u :=
  div_pos (Real.exp_pos _) (normal_pos ..)

theorem bell_sum (h : ℕ) (ζ : ℝ) : ∑ u ∈ core h, bell h ζ u = 1 := by
  simp only [bell,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (normal_pos h ζ).ne'

def packet (n h : ℕ) (δ ζ : ℝ) (c u : ℤ) :=
  Real.exp (Real.log (coeff n c) - 2*δ + (u:ℝ)*slope n c) * bell h ζ u

theorem packet_pos (n h : ℕ) (δ ζ : ℝ) (c u : ℤ) : 0 < packet n h δ ζ c u :=
  mul_pos (Real.exp_pos _) (bell_pos ..)

theorem Window.packet_le (w : Window m R δ) (hc : c ∈ centers n m R) (hu : |u| ≤ (m:ℤ)) :
    packet n h δ ζ c u ≤ Real.exp (-δ)*coeff n (c+u)*bell h ζ u := by
  have ht := w.tangent hc hu
  rw [abs_le] at ht
  apply mul_le_mul_of_nonneg_right _ (bell_pos h ζ u).le
  conv_rhs => rw [← Real.exp_log (w.inner hc hu),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem Window.packet_ge (w : Window m R δ) (hc : c ∈ centers n m R) (hu : |u| ≤ (m:ℤ)) :
    Real.exp (-3*δ)*coeff n (c+u)*bell h ζ u ≤ packet n h δ ζ c u := by
  have ht := w.tangent hc hu
  rw [abs_le] at ht
  apply mul_le_mul_of_nonneg_right _ (bell_pos h ζ u).le
  conv_lhs => rw [← Real.exp_log (w.inner hc hu),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem packet_log (n h : ℕ) (δ ζ : ℝ) (c u : ℤ) :
    Real.log (packet n h δ ζ c u) = Real.log (coeff n c) - 2*δ +
      (u:ℝ)*slope n c - ζ*(u:ℝ)^2 - Real.log (normal h ζ) := by
  rw [packet,Real.log_mul (Real.exp_pos _).ne' (bell_pos ..).ne',bell,
    Real.log_div (Real.exp_pos _).ne' (normal_pos ..).ne',Real.log_exp,Real.log_exp]
  ring

end AH.Tie
