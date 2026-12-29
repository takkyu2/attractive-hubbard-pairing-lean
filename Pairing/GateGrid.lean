module

public import Pairing.VeilLaw
public import Pairing.RayFair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite uniform threshold in the unit interval above one -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C B Ω : Type} {μ : Mean Ω} {d : C → C → ℕ}
  {p q a ε : ℝ} {X Y : Ω → Finset C} {E F : Ω → Spot C → Prop}
  {S T : Finset (Spot C)} {s t : Spot C} {k l n : ℕ}

namespace Gate
open Cubic.RayPath
variable {R I : Type} {m : ℕ} [NeZero m] {x : ℝ} {i j : Fin m}

omit [NeZero m] in
def tick (i : Fin m) : ℝ := 1 + (i.val:ℝ)/m

theorem tick_range (i : Fin m) : tick i ∈ Set.Ico (1:ℝ) 2 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have ht : (i.val:ℝ)/m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)
  unfold tick
  linarith only [ht]

theorem span (hi : |tick i - x| ≤ ε) (hj : |tick j - x| ≤ ε) (h : j.val ≤ i.val) :
    ((i.val-j.val:ℕ):ℝ) ≤ 2*ε*m := by
  have hb : (i.val:ℝ)/m - (j.val:ℝ)/m ≤ 2*ε := by
    unfold tick at *
    linarith only [(abs_le.mp hi).2,(abs_le.mp hj).1]
  rw [← sub_div] at hb
  rw [Nat.cast_sub h]
  exact (div_le_iff₀ (by exact_mod_cast NeZero.pos m : 0 < (m:ℝ))).mp hb

theorem count (x : ℝ) (hε : 0 ≤ ε) :
    ∑ i : Fin m, bit (|tick i - x| ≤ ε) ≤ 2*ε*m + 1 := by
  let U := univ.filter (fun i : Fin m => |tick i - x| ≤ ε)
  have he : ∑ i : Fin m, bit (|tick i - x| ≤ ε) = (U.card:ℝ) := by
    simp [bit,U]
  rw [he]
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; positivity
  obtain ⟨j,hj,hmin⟩ := exists_min_image U Fin.val h
  have hu : U.card ≤ ⌊2*ε*m⌋₊ + 1 := by
    rw [← card_range (⌊2*ε*m⌋₊+1)]
    refine card_le_card_of_injOn (fun i => i.val-j.val) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (span
        (mem_filter.mp hi).2 (mem_filter.mp hj).2 (hmin i hi))))
    intro i hi i' hi' hn
    have := hmin i hi
    have := hmin i' hi'
    exact Fin.ext (by dsimp only at hn; omega)
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem small (x : ℝ) (hε : 0 ≤ ε) (hm : 1 ≤ ε*m) :
    ∑ i : Fin m, bit (|tick i - x| ≤ ε) ≤ (3*ε)*m :=
  (count x hε).trans (by linarith only [hm])

end Gate
end AH.Veil
