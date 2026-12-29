module

public import Pairing.DyadicMeter
public import Pairing.VeilSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmic compression without violating the triangle inequality or dyadic separation -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

namespace Dyadic
variable {i j l m n : ℕ}

def compact (n : ℕ) : ℕ := Nat.find (show ∃ j, n ≤ span j from ⟨n,grows.id_le n⟩)

theorem fits (n : ℕ) : n ≤ span (compact n) :=
  Nat.find_spec (show ∃ j, n ≤ span j from ⟨n,grows.id_le n⟩)

theorem le_iff : compact n ≤ m ↔ n ≤ span m :=
  ⟨fun h => (fits n).trans (grows.monotone h),
    fun h => Nat.find_min' (show ∃ j, n ≤ span j from ⟨n,grows.id_le n⟩) h⟩

theorem compact_le (n : ℕ) : compact n ≤ n := le_iff.mpr (grows.id_le n)

theorem mono : Monotone compact := fun _ _ h => le_iff.mpr (h.trans (fits _))

theorem triangle (i j : ℕ) : compact (i+j) ≤ compact i + compact j :=
  le_iff.mpr ((Nat.add_le_add (fits i) (fits j)).trans (combine ..))

def metric (d : C → C → ℕ) (x y : C) := compact (d x y)

theorem measure (hd : Measure d) : Measure (metric d) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y z => ?_⟩
  · rw [metric,hd.self]
    exact Nat.eq_zero_of_le_zero (compact_le 0)
  · rw [metric,hd.symm]; rfl
  exact (mono (hd.tri ..)).trans (triangle ..)

theorem shortcut (d : C → C → ℕ) (u : Bool → C) (x y : C) :
    route (metric d) u x y ≤ route d u x y := by
  have hg (x : C) : port (metric d) u x ≤ port d u x :=
    min_le_min (compact_le _) (compact_le _)
  exact min_le_min (compact_le _) (Nat.add_le_add (hg x) (hg y))

end Dyadic

end AH.Veil
