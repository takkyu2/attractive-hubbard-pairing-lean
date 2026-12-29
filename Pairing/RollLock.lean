module

public import Pairing.RollFlag
import Mathlib.Tactic.Linarith

/-! # Preservation of read coefficients and joint costs for distant reads -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] {p : I → ℕ} {d : I → I → ℕ} {a : I × I → ℝ}
    {U : Finset I → ℝ} {S : Finset I}

def frozen (p : I → ℕ) (d : I → I → ℕ) (z : I × I → Bool) (i : I) :=
  ∃ e, z e = true ∧ i ∈ carrier p d e

variable (p d a)
theorem preserve {z : I × I → Bool} {V : Finset I → ℝ}
    (h : ∀ S, (∀ i ∈ S, frozen p d z i) → U S = V S) :
    prize p d a U z = prize p d a V z := by
  refine prod_congr rfl fun e _ => ?_
  by_cases he : z e = true
  · rw [local_term (V := V) (fun S hS => h S (fun i hi => ⟨e,he,hS hi⟩))]
  simp [bonus,he]

theorem tickets_joint (U : Finset I → ℝ) (h : Bounded a U) (J : Finset (I × I)) :
    (∑ z : I × I → Bool, if ∀ e ∈ J, z e = true then law (odds p d a U) z else 0) ≤
      ∏ e ∈ J, 2*a e := by
  let F (e : I × I) (b : Bool) := if e ∈ J ∧ b ≠ true then 0 else odds p d a U e b
  have he (z : I × I → Bool) : (if ∀ e ∈ J, z e = true then law (odds p d a U) z else 0) =
      ∏ e, F e (z e) := by
    split
    · rename_i hz
      exact prod_congr rfl fun e _ => (ite_eq_right fun hh => hh.2 (hz e hh.1)).symm
    rename_i hz
    simp only [not_forall] at hz
    obtain ⟨e,he,hh⟩ := hz
    symm
    apply prod_eq_zero (mem_univ e)
    exact ite_eq_left ⟨he,hh⟩
  simp only [he]
  rw [← Fintype.prod_sum,← prod_subset (subset_univ J) (by
    intro e _ he; simp [F,he,odds,ticket])]
  have hu (e : I × I) (he : e ∈ J) : ∑ b, F e b = odds p d a U e true := by
    simp [F,he]
  exact prod_le_prod₀ (fun e he => ((dice p d a U h).nn e true).trans_eq (hu e he).symm)
    (fun e he => (hu e he).trans_le (chance p d a U h e))

end AH.Roll
