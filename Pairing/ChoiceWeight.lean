module

public import Pairing.Candidate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical mass and conditional law of a candidate hop -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {J : Type} (b : Bin n) (R : Tape n J) (j k : J) (h : ℕ)
  (t β : ℝ)

def amplitude (i : ℕ) := dt (side n)*β*t*lengthAt b R j k i
def jumpMass := ∑ i ∈ choices b R j k h, amplitude b R j k t β i ^ 2
def chooseProb (i : ℕ) := amplitude b R j k t β i ^ 2 / jumpMass b R j k h t β

variable {t β} {U : ℝ}

theorem mass_exact (ht : 0 < t) (hU : 0 < U) (β : ℝ) :
    jumpMass b R j k h t β =
      dt (side n)*(β*scale t U)*(dt (side n)*(β*U/2)*squared b R j k h) := by
  have hh : (dt (side n)*β*t)^2 = dt (side n)*(β*scale t U)*(dt (side n)*(β*U/2)) := by
    unfold scale; field_simp
  simp only [jumpMass,amplitude,mul_pow (dt (side n)*β*t),← Finset.mul_sum,squared]
  rw [hh,mul_assoc]

theorem amplitude_pos (ht : 0 < t) (hβ : 0 < β)
    {i : ℕ} (hi : i ∈ choices b R j k h) :
    0 < amplitude b R j k t β i := by
  have hl : 0 < lengthAt b R j k i := lt_of_lt_of_le (Nat.succ_pos _) (choice_length hi)
  unfold amplitude dt
  positivity

theorem mass_pos_iff (ht : 0 < t) (hβ : 0 < β) :
    0 < jumpMass b R j k h t β ↔ (choices b R j k h).Nonempty := by
  constructor
  · intro hp
    by_contra hh
    simp [jumpMass,not_nonempty_iff_eq_empty.mp hh] at hp
  exact sum_pos fun _ hi => pow_pos (amplitude_pos b R j k h ht hβ hi) _

theorem choose_one (hm : 0 < jumpMass b R j k h t β) :
    ∑ i ∈ choices b R j k h, chooseProb b R j k h t β i = 1 := by
  unfold chooseProb
  rw [← Finset.sum_div]
  exact div_self hm.ne'

theorem reweight (hm : 0 < jumpMass b R j k h t β) (i : ℕ) :
    jumpMass b R j k h t β * chooseProb b R j k h t β i =
    amplitude b R j k t β i ^ 2 := by
  rw [chooseProb,mul_div_cancel₀ _ hm.ne']

end AH.Census.Group
