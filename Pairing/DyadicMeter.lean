module

public import Pairing.FixedMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer inverse for the balanced sum of two dyadic witness radii -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

namespace Dyadic
variable {i j l m n : ℕ}

def span : ℕ → ℕ
  | 0 => 0
  | n+1 => span n + 2^((n-2)/2)

theorem grows : StrictMono span := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [span]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem wider (n : ℕ) : span (n+1) = span n + 2^((n-2)/2) := rfl

theorem incr (h : i ≤ j) (l : ℕ) :
    span (i+l) + span j ≤ span (j+l) + span i := by
  induction l with
  | zero => simp [Nat.add_comm]
  | succ l ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc j,wider (i+l),wider (j+l)]
    have hg : 2^((i+l-2)/2) ≤ (2:ℕ)^((j+l-2)/2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem combine (i j : ℕ) : span i + span j ≤ span (i+j) := by
  simpa only [zero_add,span,add_zero,add_comm] using incr (Nat.zero_le j) i

theorem even (i : ℕ) : span (2*(i+1)) = 2^(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1+1) = 2*(i+1)+1+1 by omega,wider (2*(i+1)+1),
      wider (2*(i+1)),ih,show (2*(i+1)-2)/2 = i by omega,
      show (2*(i+1)+1-2)/2 = i by omega,pow_succ _ (i+1),pow_succ]
    omega

theorem mid (h : i ≤ j) : 2*span (i+j) ≤ span (2*i) + span (2*j) := by
  have he := incr (show 2*i ≤ i+j by omega) (j-i)
  rw [show 2*i+(j-i) = i+j by omega,show i+j+(j-i) = 2*j by omega] at he
  omega

theorem balanced (i j : ℕ) : span (i+1+(j+1)) ≤ 2^i+2^j := by
  have h : 2*span (i+1+(j+1)) ≤ span (2*(i+1)) + span (2*(j+1)) := by
    rcases le_total (i+1) (j+1) with h|h
    · exact mid h
    rw [Nat.add_comm (i+1),Nat.add_comm (span _)]
    exact mid h
  rw [even,even,pow_succ,pow_succ _ j] at h
  omega

end Dyadic

end AH.Veil
