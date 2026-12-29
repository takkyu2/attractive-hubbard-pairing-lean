module

public import Pairing.TieCells
import Mathlib.Tactic.Ring

/-! # Divergence with two reserved closed names or a single specified broken one -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable (u v : E → C) (p : Bool → C) (n : E → ℕ) (b : Y → C)
abbrev Task (n : E → ℕ) := (Σ e, Fin (n e)) ⊕ Bool
abbrev Choices (n : E → ℕ) := ∀ e, Fin (n e) → Bool
local notation "W₅" => Choices n

def exit (s : Option Bool) (i : Bool) : C :=
  if s = some i then p (!i) else p i

def request (s : Option Bool) (w : W₅) : Task n → C
  | .inl ⟨e,j⟩ => if w e j then v e else u e
  | .inr i => exit p s i

def quota := (∑ e, (n e:ℝ) • point (u e)) + profile p - profile b
def change (s : Option Bool) := profile p - profile (exit p s)
def div (t : E → ℤ) := ∑ e, (t e:ℝ) • (point (u e) - point (v e))
def tally {k : ℕ} (w : Fin k → Bool) : ℤ := (univ.filter fun j => w j).card
def flow (w : W₅) (e : E) : ℤ := tally (w e)

omit [Fintype C] in
theorem shift (i : Bool) : change p (some i) = point (p i) - point (p (!i)) := by
  cases i <;> simp [change,exit,profile]

omit [Fintype C] in
theorem stay : change p none = 0 := by simp [change,exit,profile]

omit [Fintype C] in
theorem bins {k : ℕ} (w : Fin k → Bool) (x y : C) :
    (∑ j, point (if w j then y else x)) =
      (k:ℝ) • point x - (tally w:ℝ) • (point x - point y) := by
  have he (j : Fin k) : point (if w j then y else x) =
      point x - (if w j then point x - point y else 0) := by
    split <;> simp
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,
    tally,Int.cast_natCast,Nat.cast_smul_eq_nsmul,smul_sub]

omit [Fintype C] in
theorem sum_demand (s : Option Bool) (w : W₅) :
    profile (request u v p n s w) - profile b =
      quota u p n b - change p s - div u v (flow n w) := by
  simp only [profile,request,Fintype.sum_sum_type,Fintype.sum_sigma,bins,sum_sub_distrib,
    quota,div,flow,change]
  abel

end AH.Tie
