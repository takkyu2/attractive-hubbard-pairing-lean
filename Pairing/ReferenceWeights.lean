module

public import Pairing.LocalKMS
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Probabilities and a finite price for the local reference system -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
structure Spectrum (R : SqR κ) where
  frame : SqR κ
  levels : κ → ℝ
  iso : frameᵀ * frame = 1
  spectral : R = frame * diagonal levels * frameᵀ

def resolve (R : SqR κ) (h : R.IsSymm) : Spectrum R :=
  Classical.choice (by
    obtain ⟨U,E,hu,he⟩ := split_real h.eq
    exact ⟨⟨U,E,hu,he⟩⟩)

namespace Spectrum
variable {R : SqR κ} (s : Spectrum R)

def charge (k : κ) := s.levels k + Real.log (total R 1)
def premium (k : κ) := 1 + |1-s.charge k| + Real.exp (-s.charge k)
def fee (n : ℕ) := (∑ k, s.premium k) * tariff n 1 (4^n)

omit [Nonempty κ] in
theorem fee_nn (n : ℕ) : 0 ≤ s.fee n := by
  have h : 0 ≤ ∑ k, s.premium k := sum_nonneg fun _ _ => by unfold premium; positivity
  rw [fee,tariff]
  positivity

theorem charge_sum (h : R.IsSymm) : ∑ k, Real.exp (-s.charge k) = 1 := by
  have hp := total_pos h.eq 1
  simp only [charge,neg_add,Real.exp_add,Real.exp_neg (Real.log _),
    Real.exp_log hp,← Finset.sum_mul]
  have he := total_form s.iso s.spectral 1
  simp only [weight,neg_one_mul] at he
  rw [← he,mul_inv_cancel₀ hp.ne']

omit [Nonempty κ] in
theorem premium_sum (n : ℕ) (l : ℝ) :
    ∑ k, s.premium k * tariff n l (4^n) = s.fee n * l := by
  rw [← Finset.sum_mul,fee,tariff,tariff]
  ring

end Spectrum
end AH.Effective
