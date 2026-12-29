module

public import Pairing.TieSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive reference law on the input and output offsets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable {n h m R k : ℕ} {j c u : ℤ} {ε δ b ζ : ℝ}

open QXY.Ray

abbrev Off := ℤ × ℤ

def reference (ζ : ℝ) (x : Off) := Real.exp (-|(x.1:ℝ)|) * tail (ζ/4) x.2
def volume (ζ : ℝ) := ∑' x, reference ζ x
def prior (ζ : ℝ) (x : Off) := reference ζ x / volume ζ

theorem reference_pos (ζ : ℝ) (x : Off) : 0 < reference ζ x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem reference_weight (hz : 0 < ζ) : Weight (reference ζ) := by
  have hp : Weight (fun x : ℤ => Real.exp (-|(x:ℝ)|)) := by
    refine ⟨fun _ => (Real.exp_pos _).le, ?_⟩
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  exact hp.pair (tail_weight (show 0 < ζ/4 by positivity))

theorem volume_one (hz : 0 < ζ) : 1 ≤ volume ζ := by
  have h := (reference_weight hz).sum.le_tsum (0,0)
    (fun j _ => (reference_weight hz).nn j)
  rwa [show reference ζ (0,0) = 1 by simp [reference,tail,sq]] at h

theorem prior_pos (hz : 0 < ζ) (x : Off) : 0 < prior ζ x :=
  div_pos (reference_pos ..) (zero_lt_one.trans_le (volume_one hz))

theorem prior_total (hz : 0 < ζ) : HasSum (prior ζ) 1 := by
  have ht : HasSum (reference ζ) (volume ζ) := (reference_weight hz).sum.hasSum
  have ht' := ht.div_const (volume ζ)
  rw [div_self (zero_lt_one.trans_le (volume_one hz)).ne'] at ht'
  exact ht'

def cost (m : ℕ) (δ ζ b : ℝ) := expense m δ ζ b + m + Real.log (volume ζ)

theorem Window.dominate (w : Window m R δ) (hl : h ≤ m) (hn : (n:ℝ) ≤ Real.exp b*R)
    (hz : 0 < ζ) (x : Off) (hc : j-x.1 ∈ centers n m R) (hv : |x.1| ≤ (m:ℤ)) :
    packet n h δ ζ (j-x.1) x.2 ≤ rest n h m R δ ζ j *
      (prior ζ x * Real.exp (cost m δ ζ b - ζ/4*(x.2:ℝ)^2)) := by
  have ht := w.decay hc hl hn hz hv x.2
  rw [sub_add_cancel] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (w.rest_nn hl n j)
  unfold prior reference tail cost
  rw [← Real.exp_add,← Real.exp_log (zero_lt_one.trans_le (volume_one hz)),← Real.exp_sub,
    ← Real.exp_add,Real.log_exp,Real.exp_le_exp]
  linarith [show |(x.1:ℝ)| ≤ m by exact_mod_cast hv]

end AH.Tie
