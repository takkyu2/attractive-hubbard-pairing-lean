module

public import Pairing.HazeContact
public import Pairing.FibreBoxes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sets of determinant flags visible at a given cell and radius -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

def visible (e : M.I × M.I) (x : C) :=
  ∃ i, i ∈ carrier M.o M.dist e ∧ M.G i x

def watch (l : M.I × M.I → ℕ) (s : Spot C) :=
  univ.filter fun e => l e = s.1 ∧ M.visible e s.2

omit [Fintype C] in
theorem watches {l : M.I × M.I → ℕ} {s : Spot C} {e : M.I × M.I} :
    e ∈ M.watch l s ↔ l e = s.1 ∧ M.visible e s.2 := by simp [watch]

structure FlagsAt (M : Deck u v p η) (d : C → C → ℕ) (a : ℝ) where
  span : M.I × M.I → ℕ
  nn : ∀ e, 0 ≤ M.a e
  cost : ∀ s, (∑ e ∈ M.watch span s, 2*M.a e) ≤ a^Veil.rad s
  close : ∀ e x y, M.visible e x → M.visible e y → d x y ≤ 2*(span e + 1)

namespace FlagsAt
variable {M} (h : M.FlagsAt d a)

def lit (z : M.Flags) (s : Spot C) := ∃ e ∈ M.watch h.span s, z e = true
def last := (univ.sup h.span) + 1

omit [Fintype C] in
theorem bound {z : M.Flags} {s : Spot C} (hs : h.lit z s) : s.1 < h.last := by
  obtain ⟨e,he,_⟩ := hs
  rw [← (M.watches.mp he).1]
  exact Nat.lt_succ_of_le (le_sup (f := h.span) (mem_univ _))

theorem witness (r : M.Perm) (z : M.Flags) (x : C) (hx : x ∈ M.stamp r z) :
    ∃ i, h.lit z (i,x) := by
  obtain ⟨i,hi,e,he,hi'⟩ := M.mem_hit.mp hx
  exact ⟨h.span e,e,M.watches.mpr ⟨rfl,i,hi',hi.2.2.symm ▸ hi.2.1⟩,he⟩

end FlagsAt
end Deck
end AH.Fibre
