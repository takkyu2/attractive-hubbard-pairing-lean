module

public import Pairing.VeilCube
public import Pairing.VeilReturn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Growth estimates on cells and under the shortcut identifying the two pins -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

variable [Fintype C]

def diskAt (d : C → C → ℕ) (x : C) (r : ℕ) :=
  univ.filter fun y => d y x ≤ r

theorem mem_diskAt {x y : C} {r : ℕ} : y ∈ diskAt d x r ↔ d y x ≤ r := by simp [diskAt]

def Growth (d : C → C → ℕ) (b : ℕ) := ∀ x r, (diskAt d x r).card ≤ b*(2*r+1)^4

theorem Growth.shortcut {b : ℕ} (h : Growth d b) (u : Bool → C) :
    Growth (route d u) (3*b) := by
  intro x r
  have hs : diskAt (route d u) x r ⊆
      diskAt d x r ∪ diskAt d (u false) r ∪ diskAt d (u true) r := by
    intro y hy
    rw [mem_diskAt,route,port,port] at hy
    simp only [mem_union,mem_diskAt]
    omega
  refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
  refine le_trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (h _ _) (h _ _))) (h _ _)) ?_
  rw [mul_assoc]
  omega

open QXY Cubic

theorem planar_growth : Growth (@dist n) 1 := by
  intro x r
  have he : diskAt dist x r ⊆ disk x r := by
    intro y hy
    exact mem_disk.mpr (by rw [dist_symm]; exact mem_diskAt.mp hy)
  rw [one_mul]
  exact (card_le_card he).trans ((disk_card ..).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem cubic_growth : Growth (@gap n) 1 := by
  intro x r
  have he : diskAt gap x r ⊆ ball x r := by
    intro y hy
    exact inside.mpr (by rw [reverse]; exact mem_diskAt.mp hy)
  rw [one_mul]
  exact (card_le_card he).trans (ball_card ..)

end AH.Veil
