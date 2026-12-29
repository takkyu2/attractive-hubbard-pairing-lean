module

public import Pairing.TieRest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for an arbitrary local output of a broad packet -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

def expense (m : ℕ) (δ ζ b : ℝ) :=
  m*b + b^2/(2*ζ) - Real.log (1-Real.exp (-δ))

theorem young {x y : ℝ} (hζ : 0 < ζ) (hs : |y| ≤ b) :
    x*y - ζ*x^2 ≤ b^2/(2*ζ) - ζ/2*x^2 := by
  have hy : y^2 ≤ b^2 := (sq_le_sq.mpr (hs.trans (le_abs_self _)))
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < 2*ζ)]
  nlinarith [sq_nonneg (ζ*x - y)]

theorem Window.decay (w : Window m R δ) (hc : c ∈ centers n m R) (hl : h ≤ m)
    (hn : (n:ℝ) ≤ Real.exp b * R) (hζ : 0 < ζ)
    {v : ℤ} (hv : |v| ≤ (m:ℤ)) (u : ℤ) :
    packet n h δ ζ c u ≤ rest n h m R δ ζ (c+v) *
      Real.exp (expense m δ ζ b - ζ/2*(u:ℝ)^2) := by
  have ha := w.reserve (ζ := ζ) hl n (c+v)
  have ht := w.tangent hc hv
  rw [abs_le] at ht
  have hs := slope_size w.pos hc hn
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have he : -(m*b) ≤ (v:ℝ)*slope n c := by
    have h₁ := mul_le_mul (show |(v:ℝ)| ≤ m by exact_mod_cast hv) hs (abs_nonneg _) hm
    rw [← abs_mul,abs_le] at h₁
    exact h₁.1
  have h₀ : 0 < 1 - Real.exp (-δ) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr w.margin))
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  rw [← Real.log_le_log_iff (packet_pos ..) (mul_pos (mul_pos h₀ (w.inner hc hv)) (Real.exp_pos _)),
    packet_log,Real.log_mul (mul_pos h₀ (w.inner hc hv)).ne' (Real.exp_pos _).ne',
    Real.log_mul h₀.ne' (w.inner hc hv).ne',Real.log_exp,expense]
  linarith [young (x := u) hζ hs,w.margin,Real.log_nonneg (normal_one h ζ)]

end AH.Tie
